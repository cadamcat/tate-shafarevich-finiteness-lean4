-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Mesh
public import OAI.NumberTheory.EllipticRank.Shield.Lower

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev span := t.s.m z.n

lemma weight_nonneg (a : Stencil) (i : a.I) : 0 ≤ t.weight a i := by
  unfold weight
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   let q3 := q2.G
   let q4 := density (tile t a i)
   let q5 := Scale.res q3 q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q3
   let q10 := Tropic.Step.one q8
   have q11 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q12 := q2.bar
   have q13 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q12 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q14 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q12 q10 (And.left q11) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q16 := Tropic.Step.two q8
   let q17 := Scale.R.val q5
   let q18 := q4 - q17
   let q19 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q17
   let q20 := Tropic.Op.sub q8 q4 q10
   let q21 : (Tropic.Basis q8) := { base := 9, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q18) (Tropic.fork q8 1 (fun h => q10) fun h => q19)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q17) fun h => q20) (Tropic.fork q8 5
     (fun h => q4) fun h => Tropic.Step.zero q8)) }
   have q22 := @Iff.mp (q4 ≤ 1) (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q4 q10) (And.right (@density_bounds plain z qi1 t a i))
   have q23 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q8 q21 4 q20 9 rfl rfl) q22
   have q34 := fun (q6 : ¬Tropic.Cmp q8 q9 q4 q10) => have q29 := (fun (q27 : Tropic.Good q8 true true q4) => have q28 := (Tropic.Step.sign_zero q8 q4 (And.left (@density_bounds plain z qi1 t a i)) q27 :);
     (Tropic.Step.cmp_z _ _ _ _ q6 q28 :) :); have q31 := (fun (q15 : ¬Tropic.Cmp q8 q16 q4 q10) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q21 1 q10 9 rfl rfl) q15 :); have q25 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q23 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q4 _ (@Tropic.Lin.radd q8 _ _ _
     (@Tropic.spot_intro q8 _ 4 _ 9 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 1 q10 9 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 5 q4 9 rfl rfl) (@Tropic.Op.subRow q8 q4 q10))) _ q25 :); (Tropic.Lin.finish q8 q21 true q4 true (Tropic.Pack.spot
     (Nat.pow 9 5)) (@Tropic.spot_intro q8 _ 5 q4 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q26 0 (@Tropic.checked q8 q21 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q21 5 q4 9 rfl rfl) _ _ (Tropic.spot_intro q8 q21 1 q10 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q8 q9) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 1 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 q4 9 rfl rfl) q6 q14 _ q32 (@Tropic.checked q8 q21 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :)
   have q35 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q34)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q18) (@Iff.refl _) q35
   have q38 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q8 q21 5 q4 9 rfl rfl) (And.left (@density_bounds plain z qi1 t a i))
   have q61 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q8 q21 _ (@Tropic.Lin.radd q8 q21 q19 _ (Tropic.spot_intro q8 q21 2 q19 9 rfl rfl) q17 _ (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) _ _
     (@Tropic.spot_intro q8 q21 6 _ 9 rfl rfl) (@Tropic.Op.subRow q8 _ q17)))
   have q62 := Tropic.spot_intro q8 q21 6 (Tropic.Step.zero q8) 9 rfl rfl
   have q70 := Tropic.checked q8 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   have q72 := fun (q1 : ¬0 ≤ q5) => have q43 := (fun (q42 : Tropic.Good q8 true false q17) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q5) q42) :); have q45 := (fun (q37 : ¬Tropic.Promo q8 true q17 q18) =>
     have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q18 9 rfl rfl) q37 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q39 :);
     have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q21 _ q17 _ (@Tropic.Lin.radd q8 q21 q18 _ (@Tropic.spot_intro q8 q21 0 q18 9 rfl rfl) q17 _ (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) q4 _
     (Tropic.spot_intro q8 q21 5 q4 9 rfl rfl) (@Tropic.Op.subRow q8 q4 q17))) _ q40 :); (Tropic.Lin.finish q8 q21 true q17 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 0))))) q41 0 (@Tropic.checked q8 q21 _ 9 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45) :); have q49 := (fun (q47 : Tropic.Good q8 false false q17) =>
     have q48 := (@Iff.mpr _ (Tropic.Good q8 true false q17) (@RTrop.le q3 0 q5) (Tropic.Step.of_zero q8 q17 false q47) :); (q1 q48 :) :); have q54 := (fun (q51 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q3 0) q17) =>
     have q52 := (Tropic.Step.of_zero q8 q17 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q17) q51) :); have q53 := (@Iff.mpr _ (Tropic.Good q8 true false q17) (@RTrop.le q3 0 q5) q52 :); (q1 q53 :) :); have q55 := (Tropic.Op.impApp _ _
     (@Scale.R.gap q3 0 q5) (Iff.mpr (@Iff.refl _) q54) :); have q57 := (fun (q50 : ¬Tropic.Cmp q8 q9 q10 q19) => @Iff.mp _ (¬¬Grow q9 1 q19) (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q21 1 q10 9 rfl rfl) _ _ (Tropic.spot_intro q8 q21 2 q19 9 rfl rfl) (Classical.byContradiction q57) q14 (Tropic.Mag.rootMark q8 q9) :); have q59 := (Tropic.Mag.weak _ _ _ q16 _ _
     (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) _ _ (Tropic.spot_intro q8 q21 0 q18 9 rfl rfl) q46 q49 (Tropic.Mag.twoMark q8 q9) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q14 :); have q67 := (fun
     (q60 : ¬Tropic.Cmp q8 q16 q19 q17) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) q60 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))
     (Tropic.Lin.ofGood _ _ false q19 true _ _ q62 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q63 :); (Tropic.Lin.finish q8 q21 false q19 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q8 q21 2 q19 9 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q8 q21 _ 9 rfl rfl) q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 2 q19 9 rfl rfl) _ _
     (Tropic.spot_intro q8 q21 3 q17 9 rfl rfl) (Classical.byContradiction q67) q65 (Tropic.Mag.twoMark q8 q9) :); have q69 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q59 _ q68) :);
     have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q18 9 rfl rfl) _ _ (Tropic.spot_intro q8 q21 1 q10 9 rfl rfl) q36 (Tropic.Step.cmp_link _ q16 _ _ q46 q49) _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :)
   exact Classical.byContradiction q72)

private lemma density_sum_std {L : Type} [Fintype L] [Nonempty L]
    (n : ℕ) [Fintype (Fin n)] (b : L → ℕ) (h : ∀ k, b k < n) :
    (∑ i : Fin n, (∑ k, if b k = i then (1:ℝ) else 0) / Fintype.card L) = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity), Finset.sum_comm]
  suffices ∀ k, (∑ i : Fin n, if b k = i then (1:ℝ) else 0) = 1 by simp [this]
  intro k
  rw [Finset.sum_eq_single (⟨b k, h k⟩ : Fin n)]
  · simp
  · intros; split; exact False.elim (by simp_all)
    rfl
  · simp

lemma weight_sum (a : Stencil) [z.G.Small a.I] :
    Scale.sum (t.weight a) = 1 := by
  unfold weight
  rw [Scale.sum_res (by (rename_i p4_1 p4_2; exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (Stencil.I a)) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (fun i =>
                           instLawElInternalSpaceDyn.{0} (Stencil.I a)) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i i_1 => @density (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1
                           (@tile plain z p4_1 t a i_1)) fun J r x a_1 => @Transfer.Prog.plot_read.{1, 0} J (@Sigma.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2) fun ρ => ρ.1.2 → Bool) (fun ρ =>
                           Real) (fun ρ => @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Finset.sum.{0, 0} ρ.1.1.2 Real Real.instAddCommMonoid
                           (@Finset.univ.{0} ρ.1.1.2 ρ.1.2) fun s => @ite.{1} Real (@Eq.{1} Bool (ρ.2 s) true) (instDecidableEqBool (ρ.2 s) true) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                           (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} ρ.1.1.2 ρ.1.2))) (fun i =>
                           Transfer.Prog.push.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)
                           (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Fintype.{0} ρ.2) (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ =>
                           Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (@idxFin.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1))
                           (@tile plain z p4_1 t a (x i))) (fun i => fixed.{0} Real) (fun i => @density._proof_1 (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1 (@tile plain z p4_1 t a (x i))) (@Transfer.Prog.plot_push.{1, 0} J
    (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2) (fun ρ => ρ.1.2 → Bool) (fun i => Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i =>
    Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Fintype.{0} ρ.2) (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type)
    (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (@idxFin.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1)) (fun i => @tile plain z p4_1 t a (x i))
    (@legal_auto.{2, 2} (NSA.Obj.El.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2)))) (internalSpace.{2} Dyn.{1})
    (instLawElInternalSpaceDyn.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2))))
    (instAllLegalEl.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2)))) (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Fintype.{0} ρ.2)
      (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain
      (@Plates.toSheets plain z)).L) (@idxFin.{0} (@Sheets.toChassis plain
      (@Plates.toSheets plain z)).L p4_1)) J) (@Transfer.Prog.plot_read.{1, 0} J (@Sigma.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) fun ρ => ρ.1.2 → Nat) (fun ρ => ρ.1.1.2 → Bool) (fun ρ => @Function.comp.{1, 1, 1} ρ.1.1.2 Nat Bool ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) (fun ρ => ρ.1.2 → Nat) (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) Button (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Stencil.switch a (x i))) (@index plain z p4_1 t)) (fun i => Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => @select._proof_1 (@Sheets.toChassis plain (@Plates.toSheets plain z)).L (@index plain z p4_1 t) (Stencil.switch a (x i))) (@Transfer.Prog.plot_push.{1, 0} J (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) (fun ρ => ρ.1.2 → Nat) (fun i => Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) Button (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Stencil.switch a (x i))) (fun i => @index plain z p4_1 t) (@Transfer.Prog.plot_push.{1, 0} J (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) (fun i => Button) (fun i => Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => Stencil.switch a (x i)) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (instAllLegalEl.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) fun ρ => Fin ρ.2) (fun ρ =>
    Nat → Bool) (fun ρ k => @decide (@Eq.{1} Nat (ρ.1.1.2 k) (@Fin.val ρ.1.2 ρ.2)) (instDecidableEqNat (ρ.1.1.2 k) (@Fin.val ρ.1.2 ρ.2))) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) (fun ρ => Fin ρ.2) (Stencil.I a) (Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) (x i)) (fun i => Button) (fun i => Stencil.switch._proof_1 a (x i)) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) (fun ρ => Fin ρ.2) (fun i => Stencil.I a) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) x (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) J) ‹@Plot.{1, 1} J (fun i => NSA.Obj.El.{0} (Stencil.I a)) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (Stencil.I a)) x›))) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (instAllLegalEl.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (@index plain z p4_1 t) J)))))) (
                                fun i => by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 _
                                             let q2 := z.toSettings
                                             let q3 := q2.G
                                             let q4 := density (tile t a i)
                                             have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                             let q8 := q2.bar
                                             let q9 := Tropic.Step.one q7
                                             have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                             have q13 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 2 (Tropic.Op.sub q7 q4 q9) 7 rfl rfl
                                             have q14 := @Iff.mp (q4 ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 q9)) (Tropic.Op.leSub q7 q4 q9) (And.right (@density_bounds plain z qi1 t a i))
                                             have q15 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 0 q9 7 rfl rfl
                                             have q23 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) 1 q4 7 rfl rfl
                                             have q25 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 7 1))))) 7 rfl rfl
                                             have q27 := fun (q1 : ¬Scale.Mod q3 q4) => have q20 := (fun (q18 : Tropic.Good q7 true true q4) => have q19 := (Tropic.Step.sign_zero q7 q4 (And.left (@density_bounds plain z qi1 t a i)) q18 :);
                                               (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1 q19 :) :); have q22 := (fun (q12 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 q9) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :);
                                               have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q4 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 2 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 0 q9 7 rfl rfl) q4 _
                                               (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (@Tropic.Op.subRow q7 q4 q9))) _ q16 :); (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4)
                                               fun h => Tropic.Op.sub q7 q4 q9) }) true q4 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q17 0 (@Tropic.checked q7 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q15 (Classical.byContradiction q22)
                                               (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1) (Tropic.Mag.twoMark q7 (Scale.v q3)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q23 q1 q11 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                             exact Classical.byContradiction q27)), ← z.G.res_one]
  apply congrArg
  have ne := z.nonempty
  have b := a.bound
  (suffices q0 : ∀ (capture : Type), (Nonempty capture) → ∀ (x11 : ℕ → ℕ), ∀ (x12 : ℕ), (∀ (i : ℕ), x11 i < x12) → ∀ (x14 : Finite (Fin x12)), ∀ (x15 : Fintype capture), ∀ (x16 : capture → ℕ), @Eq ℝ (@FMeasure.eval (Fin x12)
     (@FMeasure.count (Fin x12) (@Finset.univ (Fin x12) (@Fintype.ofFinite (Fin x12) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin x12⟩, x14⟩)))) (fun i => (∑ s, if ((fun k => decide (x11 k = i.val)) ∘ x16) s = true then 1 else 0) / Nat.cast
     (Fintype.card capture))) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.L
      let q39 := FintObj q4
      let q47 := Line q4
      have q48 := instHFiniteHFin a.n
      let q49 := HMeasure.count (HFinset.univ (Stencil.I a))
      let q50 := opackOn (HFinset.pred (HMeasure.supp q49)) fun i => density (tile t a i)
      have q55 := @HMeasure.count._proof_1 (Stencil.I a) (HFinset.univ (Stencil.I a))
      have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q96 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℕ) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7 (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q94 := (fun
        (q10 : ShelfModel.Sample → ℕ → ℕ) (q11 : Rep q5.stage a.bucket q10) => have q92 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q5.stage a.n q12) => have q26 := (fun (q14 : NSA.Obj.El (fixed ℕ)) (q15 : Reidx q5.stage)
        (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.tr_std q15.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q18 (@Transfer.tr_std q15.stage Type ℕ) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ a.bucket _ (fun i => q10 (q15.run i)) q19 (Rep.reidx q11 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
        (fixed ℕ) _ q14 _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) a.bucket q14) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval a.bucket q14) _
        (fun i => q10 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q12 (q15.run i)) q23 (Rep.reidx q13 q15) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :) :); have q27 := (@Transfer.tr_all q5.stage (fixed ℕ) (fun i => ℕ) (fun i => ieval a.bucket i < a.n) (fun i i_1 => q10 i i_1 < q12 i)
        (@Transfer.tr_std q5.stage Type ℕ) q26 :); have q91 := (fun (q28 : Reidx q5.stage) (q29 : ∀ (i : ShelfModel.Sample) (i_1 : ℕ), q10 (q28.run i) i_1 < q12 (q28.run i)) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (Stencil.I a) _ (fun i => Fin (q12 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ a.n q12 q13 q28))) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q30 :); have q89 := (fun (q32 : Reidx q28.stage)
        (q33 : ∀ (i : ShelfModel.Sample), Finite (Fin (q12 (q28.run (q32.run i))))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q28.run (q32.run i))))
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q28) q32) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q34 :); have q88 := (fun
        (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run (q28.run (q32.run (q36.run i)))))) (q38 : Rep q36.stage (I := q39) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run (q28.run (q32.run
        (q36.run i)))))) idxFin q37) => have q40 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q28) q32) q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q28.run (q32.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q41 (@Transfer.tr_std q36.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q28) q32) q36 :); have q69 := (Rep.reidx
        (Rep.reidx (Rep.reidx q11 q28) q32) q36 :); have q87 := (fun (q44 : Reidx q36.stage) (q45 : (i : ShelfModel.Sample) → q2 (q5.run (q28.run (q32.run (q36.run (q44.run i))))) → ℕ) (q46 : Rep q44.stage t.index q45) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q12 (q28.run (q32.run (q36.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q51 q44) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stencil.I a) _ (fun i => Fin (q12 (q28.run (q32.run (q36.run
        (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) q53 :); have q57 := (fun (q56 : ShelfModel.Sample) => q33 (q36.run (q44.run q56)) :); have q58 := (@Transfer.Prog.models_assumeProof q44.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stencil.I a)) q48 (fun i => ⟨PUnit.unit, Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))⟩) q57 q54 :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q48) _ q58 :); have q60 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Stencil.I a))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stencil.I a)) (HFinset.univ (Stencil.I a)) (fun i => ⟨PUnit.unit, Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))⟩) (fun
        (i : ShelfModel.Sample) => @Finset.univ (Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))) (Fintype.ofFinite (Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))))) q54 q59 :); have q61 := (@Transfer.Prog.models_push q44.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Stencil.I a)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stencil.I a)) q49 (fun i => ⟨PUnit.unit, Fin (q12 (q28.run
        (q32.run (q36.run (q44.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))) (@Finset.univ (Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))) (Fintype.ofFinite (Fin
        (q12 (q28.run (q32.run (q36.run (q44.run i))))))))) q54 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q60) :); have q78 := (fun (q62 : NSA.Obj.El (Stencil.I a)) (q63 : Reidx q44.stage) (q64 : (i : ShelfModel.Sample) → Fin (q12 (q28.run
        (q32.run (q36.run (q44.run (q63.run i))))))) (q65 : Rep q63.stage q62 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q28.run (q32.run (q36.run (q44.run
        (q63.run i))))))) (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q40 q44) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q39 _ idxFin _ (fun i => q37 (q44.run
        (q63.run i))) q66 (Rep.reidx (@Rep.reidx _ q39 _ _ q37 q38 q44) q63) :); have q68 := (@select._proof_1 q4 t.index (Stencil.switch a q62) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) _ a.bucket _
        (fun i => q10 (q28.run (q32.run (q36.run (q44.run (q63.run i)))))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q69 q44) q63) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q12
        (q28.run (q32.run (q36.run (q44.run (q63.run i)))))) q70 (@Rep.reidx _ _ _ a.n _ (Rep.reidx q51 q44) q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (Stencil.I a) _ q62 _ q64 q71 q65 :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Stencil.switch._proof_1 a q62) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ (Stencil.switch a q62) _ (fun i k => decide (q10 (q28.run (q32.run
        (q36.run (q44.run (q63.run i))))) k = (q64 i).val)) q66 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q47 _ t.index _ (fun i => q45 (q63.run i)) q74 (@Rep.reidx _ q47 _ t.index q45 q46 q63) :);
        have q76 := (@Transfer.Prog.models_push q63.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) q39
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) idxFin) (tile t a q62) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q28.run (q32.run (q36.run (q44.run (q63.run i))))))⟩, q37 (q44.run
        (q63.run i))⟩) (fun i => (fun k => decide (q10 (q28.run (q32.run (q36.run (q44.run (q63.run i))))) k = (q64 i).val)) ∘ q45 (q63.run i)) q67 (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q75) :); (Transfer.Prog.rep_read _ _ _ _ _
        (@density._proof_1 q4 qi1 (tile t a q62)) _ q76 :) :); have q79 := (@opackOn_rep q44.stage (Stencil.I a) (fixed ℝ) (fun i => density (tile t a i)) (fun i => Fin (q12 (q28.run (q32.run (q36.run (q44.run i)))))) (fun i => ℝ)
        (fun i i_1 => (∑ s, if ((fun k => decide (q10 (q28.run (q32.run (q36.run (q44.run i)))) k = i_1.val)) ∘ q45 i) s = true then 1 else 0) / Nat.cast (Fintype.card (q2 (q5.run (q28.run (q32.run (q36.run (q44.run i)))))))) q53
        (@Transfer.tr_std q44.stage Type ℝ) q78 (HFinset.pred (HMeasure.supp q49)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (Stencil.I a) (fixed ℝ)) _ q50 _ (fun i i_1 => (∑ s, if ((fun k => decide (q10
        (q28.run (q32.run (q36.run (q44.run i)))) k = i_1.val)) ∘ q45 i) s = true then 1 else 0) / Nat.cast (Fintype.card (q2 (q5.run (q28.run (q32.run (q36.run (q44.run i)))))))) q61 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.eval._proof_1 (Stencil.I a) q49 q50) _ q80 :); have q82 := (Transfer.tr_eq _ _ (hsum fun i => density (tile t a i)) _ _ _ q81 (@Transfer.tr_std q44.stage ℝ 1) :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 _ (q6
        (q28.run (q32.run (q36.run (q44.run q83))))) _ _ (q29 (q32.run (q36.run (q44.run q83)))) (q33 (q36.run (q44.run q83))) (q37 (q44.run q83)) (q45 q83) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q82 q85) :) :);
        (Transfer.discharge _ _ q47 _ _ q43 q87 :) :); (Transfer.discharge _ _ q39 _ _ q35 q88 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin a.n)) _ (Transfer.tr_fact (IsHFinite (Stencil.I a)) _ q31) q89 :) :);
        (Transfer.dischargeProof _ _ _ b _ q27 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q9 q94 :) :); (Transfer.dischargeProof _ _ _ ne _
        (Transfer.tr_nonempty _ _ q3) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q98 :)
      exact Transfer.doneClose _ _ q100); clear ne b; intro capture ne capture capture b capture capture capture)
  rw [FMeasure.eval_count]
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact @density_sum_std _ _ ne _ (Fintype.ofFinite _) _ (fun _ => b _)

abbrev spanNorm := ((t.span : ℝˢ)+1) / z.n

lemma norm_mod : z.G.Mod t.spanNorm := by
  unfold spanNorm span
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 := q3.n
   let q6 : (Hy ℝ) := hnatCast (Slot.m t.s q5)
   let q7 := q6 + 1
   let q8 : (Hy ℝ) := hnatCast q5
   let q9 := q7 / q8
   have q10 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.v (Params.d q2)
   let q14 := q3.bar
   let q15 := Tropic.Step.one q12
   have q16 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q15) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
   let q17 := Scale.v q3.r
   have q18 := Tropic.Step.cmp_link q12 q17 q14 q15 (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q16)
   let q19 : (Hy ℝ) := hnatCast q3.T
   let q20 := q19 ^ 4
   let q21 := Slot.t t.s
   let q22 := q8 * q21
   let q23 := q22 + 1
   let q24 := Tropic.Op.sub q12 q23 q6
   let q25 := Params.slotCap q2
   let q26 := Params.floorWide q2
   let q27 := Scale.v q3.h
   let q28 := Scale.v q4
   let q29 := Tropic.Op.sub q12 q22 q6
   let q30 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q15) (Tropic.fork q12 1 (fun h => q9) fun h => q8)) (Tropic.fork q12 3 (fun h =>
                                       Tropic.Op.inv q12 q8) (Tropic.fork q12 4 (fun h => q7) fun h => q19))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h => q24) fun h => q6)) (Tropic.fork q12 9 (fun h =>
                                       q22) (Tropic.fork q12 10 (fun h => q23) fun h => Tropic.Op.sub q12 q21 q25)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q25) (Tropic.fork q12 13 (fun h => q21) fun h =>
     Tropic.Step.cost q12 q25)) (Tropic.fork q12 15 (fun h => q26) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q26) fun h => q13))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => Tropic.Step.cost q12 q13) (Tropic.fork q12 19
     (fun h => q14) fun h => q27)) (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h => Tropic.Step.cost q12 q27) fun h => q28) (Tropic.fork q12 23 (fun h => Tropic.Step.cost q12 q28) fun h => q29)))) }
   have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl)
   have q32 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q31) 4
   let q33 := Scale.v q3.sharp
   have q34 := @Iff.mp _ (¬Tropic.Cmp q12 q33 q8 q20) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q35 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q30 2 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 3 _ 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q34)
   have q36 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q12 q33 q19 q15) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
   have q38 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q30 5 q19 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 6 q20 31 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q37)
   have q39 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q44 := fun (q42 : Tropic.Good q12 false false q20) => Tropic.Step.cmp_z _ _ _ _ q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q19 q20 3 rfl) q42)
   have q45 := Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q12 q30 6 q20 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 2 q8 31 rfl rfl) q34 q44
   have q46 := Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.times q12 q30 q28 _ (@Tropic.Mag.strong q12 q30 q28 q33 q15 _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q19 _ (Tropic.spot_intro q12 q30 5 q19 31 rfl rfl) q37 q18) 4)
   let q48 := Tropic.Step.two q12
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q30 7 q24 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 8 q6 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 10 q23 31 rfl rfl) (Tropic.Op.subRow q12 q23 q6)
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q22 _ (@Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) q15 _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q23 _
     (@Tropic.spot_intro q12 q30 10 q23 31 rfl rfl) rfl)) _ q49
   have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q30 _ (@Tropic.Lin.radd q12 q30 q6 _ (@Tropic.spot_intro q12 q30 8 q6 31 rfl rfl) q15 _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q7 _
     (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) rfl)) _ q50
   have q69 := fun (q67 : Tropic.Good q12 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q12 true true q21) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q21) (Slot.t_pos t.s) (Tropic.Step.of_zero q12 q21 true q67)
   have q70 := Tropic.Step.prod_nz q12 q8 q21 q22 rfl (Tropic.Step.cmp_z _ _ _ _ q34) q69
   have q71 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q30 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 13 q21 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) rfl q70
   let q72 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q28 q25) q26) q13) q17) q27
   have q75 := Tropic.Mag.leftMark q12 q72 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q28 q25) q26) q13) q17) q27 (Tropic.Mag.rootMark q12 q72)
   have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
   have q77 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q76)
   have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q30 14 _ 31 rfl rfl) q77
   let q79 := Scale.v q3.u
   have q80 := @Iff.mp _ (¬Tropic.Cmp q12 q79 q25 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q81 := Tropic.spot_intro q12 q30 14 (Tropic.Step.cost q12 q25) 31 rfl rfl
   have q82 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 12 q25 31 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q12 q72)
   have q86 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q21 q25)) (Tropic.Op.leSub q12 q21 q25) (@And.right _ _ (@And.right _ _ (@live plain z _ t)))
   have q87 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q12 q30 11 _ 31 rfl rfl) q86
   have q91 := fun (q84 : ¬Tropic.Promo q12 true q21 q25) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q30 12 q25 31 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 12))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q30 _ q21 _ (@Tropic.Lin.radd q12 q30 _ _
     (@Tropic.spot_intro q12 q30 11 _ 31 rfl rfl) q25 _ (Tropic.spot_intro q12 q30 12 q25 31 rfl rfl) q21 _ (Tropic.spot_intro q12 q30 13 q21 31 rfl rfl) (@Tropic.Op.subRow q12 q21 q25))) _ q88 :);
     (Tropic.Lin.finish q12 q30 true q21 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q12 q30 13 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
        (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) q89 0
        (@Tropic.checked q12 q30 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q21) (Slot.t_pos t.s)) :)
   have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
   have q93 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 13 q21 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 12 q25 31 rfl rfl) q92 q69 (Tropic.Mag.twoMark q12 q72)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q12 q25 q26 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q30 16 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q72 _ q26 q76)
   have q98 := @Iff.mp _ (¬Tropic.Cmp q12 q79 q26 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q99 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 15 q26 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 16 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q26) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q12 q72)
   have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q31) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
   have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 15 q26 31 rfl rfl) q96 q18 _ q100 (@Tropic.checked q12 q30 _ 31 rfl rfl)
   have q102 := @Iff.mp _ (¬Tropic.Cmp q12 q26 q13 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q103 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q30 18 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q72 _ q13 (Tropic.Mag.leftMark _ _ _ _ q75))
   have q104 := @Iff.mp _ (¬Tropic.Cmp q12 q79 q13 q15) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
   have q105 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 17 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q12 q72)
   have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q31) _ (Tropic.Mag.plus _ _ _ _ q103 _ q105)
   have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 17 q13 31 rfl rfl) q102 q18 _ q106 (@Tropic.checked q12 q30 _ 31 rfl rfl)
   have q110 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q30 21 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q72 _ q27 (Tropic.Mag.rootMark q12 q72))
   have q111 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q27 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q10))
   have q112 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 20 q27 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 21 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q27) (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q12 q72)
   have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q31) _ (Tropic.Mag.plus _ _ _ _ q110 _ q112)
   have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 20 q27 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q10))) q18 _ q113
     (@Tropic.checked q12 q30 _ 31 rfl rfl)
   have q115 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q76)
   have q116 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q30 23 _ 31 rfl rfl) q115
   have q117 := @Iff.mp _ (¬Tropic.Cmp q12 q27 q28 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q10))
   have q118 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q12 q30 22 q28 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 23 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q28) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q12 q72)
   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q31) _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 22 q28 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q10))) q18 _ q119
     (@Tropic.checked q12 q30 _ 31 rfl rfl)
   have q130 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzPlus q12 q30 _ (@Tropic.Lin.radd q12 q30 q29 _ (@Tropic.spot_intro q12 q30 24 q29 31 rfl rfl) q6 _ (Tropic.spot_intro q12 q30 8 q6 31 rfl rfl) q22 _
     (Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) (@Tropic.Op.subRow q12 q22 q6)) _ (@Tropic.Lin.rzPlus q12 q30 _ (@Tropic.Lin.radd q12 q30 q22 _ (Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) q15 _
     (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q23 _ (Tropic.spot_intro q12 q30 10 q23 31 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q12 q30 _ q49)))
   have q132 := @Iff.mp _ (Tropic.Good q12 true true q29) (Tropic.Op.leSub q12 q22 q6) (@And.left _ _ (@Slot.m_bounds _ q5))
   have q133 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q12 q30 24 q29 31 rfl rfl) q132
   have q137 := fun (q135 : Tropic.Good q12 true true q24) => Iff.mp (Tropic.Op.ltNot q12 q6 q23) (@And.right _ _ (@Slot.m_bounds _ q5)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q23 q6) q135)
   have q139 := fun (q129 : ¬Tropic.Cmp q12 q48 q24 q15) => have q131 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q129 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 0))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) q133 :); (Tropic.Lin.finish q12 q30 true q24 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q30 7 q24 31 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot
                                                                                             (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q134) 0
                                                                                             (@Tropic.checked q12 q30 _ 31 rfl rfl) q137 :)
   have q143 := fun (q140 : Tropic.Good q12 false false q24) => have q141 := (@Iff.mpr _ (Tropic.Good q12 true true q24) (Tropic.Op.leSub q12 q23 q6) (Tropic.Step.of_zero _ _ true q140) :);
     (Iff.mp (Tropic.Op.ltNot q12 q6 q23) (And.right (Slot.m_bounds t.s q5)) q141 :)
   have q144 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q30 7 q24 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) (Classical.byContradiction q139) q143 (Tropic.Mag.twoMark q12 q28)
   have q146 := Tropic.checked q12 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 0)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
     (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))))) 31 rfl rfl
   have q148 := fun (q1 : ¬Scale.Mod q4 q9) => have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q30 q28 _ (@Tropic.Mag.ofMul q12 q30 q7 _ (@Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q30 3 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) (@Tropic.Op.divRow q12 q7 q8) (@Tropic.Step.cmp_z q12 q28 q9 q15 q1))) _ q39 :); have q41 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q32 _ q36) _ q40 :); have q53 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.ofUnit q12 q30 q28 _ (@Tropic.Mag.ofMul q12 q30 q7 _ (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q30 3 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) (@Tropic.Op.divRow q12 q7 q8) (@Tropic.Step.cmp_z q12 q28 q9 q15 q1))) :); have q56 := (fun (q54 : Tropic.Good q12 false false q7) =>
     Tropic.Step.cmp_z q12 q28 q9 q15 q1 (@Tropic.Step.prod_left q12 q7 _ q9 (@Tropic.Op.divRow q12 q7 q8) q54) :); have q62 := (fun (q52 : Tropic.Cmp q12 q48 q7 q15) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q52 q56 (Tropic.Mag.twoMark q12 q28) :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q30 q28 _
     (@Tropic.Mag.strong q12 q30 q28 q33 q15 _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q19 _ (Tropic.spot_intro q12 q30 5 q19 31 rfl rfl) q37 q18) 4) _ q57 :); have q59 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q30 q28 _ q39 _ q45) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q53) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _
     (Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) q1 q18 _ q60 (@Tropic.checked q12 q30 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q62 :); have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q63 2 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q51) _ q64 :);
     have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q30 _ _ (@Tropic.Mag.ofMul q12 q30 q7 _ (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q30 3 _ 31 rfl rfl) q9 _
     (Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) (@Tropic.Op.divRow q12 q7 q8) (@Tropic.Step.cmp_z q12 q28 q9 q15 q1))) _ (Tropic.Mag.ofUnit _ _ q72 _ q71) :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q30 _ _
     (@Tropic.Mag.ofUnit q12 q30 _ _ q31) _ (@Tropic.Mag.ofUnit q12 q30 _ _ (Tropic.Mag.negUnit _ _ _ q35))) _ q73 :); have q122 := (fun (q66 : Tropic.Cmp q12 q48 q7 q22) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) q66 q56 (Tropic.Mag.twoMark q12 q72) :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q82) _
     (Tropic.Mag.plus _ _ _ _ q83 _ q93) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q74 _ q94)
     (@Tropic.checked q12 q30 _ 31 rfl rfl) :); have q108 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q101) q107 :); have q109 := (Tropic.Mag.joinOut _ _ _ _ q108 (@Tropic.Mag.forceOut q12 q30 q72 q13 q15 _
     (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) q14 _ (@Tropic.spot_intro q12 q30 19 q14 31 rfl rfl) q16 q18 _ (@Tropic.Mag.weak q12 q30 q72 q17 q14 _ (@Tropic.spot_intro q12 q30 19 q14 31 rfl rfl) q15 _
     (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q12 q72 _ q17 q75)) (@Tropic.checked q12 q30 _ 31 rfl rfl)) :); have q121 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q109 q114) q120 :); (Tropic.Mag.finish _ _ q121 :) :); have q123 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q30 9 q22 31 rfl rfl) q122 :); have q127 := (fun
     (q47 : ¬Tropic.Cmp q12 q48 q7 q24) => have q124 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q30 7 q24 31 rfl rfl) q47 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q123
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q124 :); (Tropic.Lin.finish q12 q30 false q7 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
     (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 7))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q125) 0 (@Tropic.checked q12 q30 _ 31 rfl rfl) q56 :) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q30 4 q7 31 rfl rfl) _ _
     (Tropic.spot_intro q12 q30 7 q24 31 rfl rfl) (Classical.byContradiction q127) q56 (Tropic.Mag.twoMark q12 q28) :); have q145 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q128 _ q144) :);
     have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q30 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q12 q30 1 q9 31 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q41 _ q145) q146 :); (Tropic.Mag.finish _ _ q147 :)
   exact Classical.byContradiction q148)

variable (p : Profile t.span) {n : ℕˢ} (hn : 0 < n)

set_option maxHeartbeats 4000000 in
lemma mu_width (i : HFin n) :
    (t.out (p.high hn) i).mu - (t.out (p.low hn) i).mu ≤ t.spanNorm / n := by
  unfold out cut Slot.mu Slot.ell
  rw [z.notch_t, z.notch_t, z.notch_I, z.notch_I, ← sub_mul]
  have hw := p.width hn i
  have npos : 0 < (n : ℝˢ) := by (suffices q0 : ∀ {n : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) n → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                    (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                                       (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i))
                                       (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                       (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                       (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ hn _ q6 q16 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                     exact Transfer.doneClose _ _ q19); clear n hn mu_width i hw; intro n hn); exact_mod_cast hn
  have pos : 0 ≤ t.spanNorm / n :=
    div_nonneg (div_nonneg (by (suffices q0 : ∀ (capture : Stamp) (capture_1 : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real
                                  (@AddZero.toZero Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddCommMonoid.toAddMonoid Real (@Semiring.toAddCommMonoid Real (@Ring.toSemiring Real (@DivisionRing.toRing Real
                                  (@Field.toDivisionRing Real Real.instField)))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast (Stamp.m capture capture_1)) (@OfNat.ofNat Real (nat_lit 1)
                                  (@One.toOfNat1 Real Real.instOne))) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   have q7 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (span t)) 1
                                   have q22 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q20 := (fun
                                     (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 t.s q2) => have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 t.s z.n) _
                                     (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ (span t) _ (fun i => Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (span t)) _ q9 :);
                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (span t)) _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q10 :);
                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
                                     (span t) + 1) _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i)) + 1) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
                                     have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15) (q4 q15) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q20 :)
                                   exact Transfer.doneClose _ _ q22); intro capture capture); positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                               let q2 : (Hy ℝ) := hnatCast z.n
                                                                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                               have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5
                                                                                                                 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q3)
                                                                                                               have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                                                                                               exact Classical.byContradiction q8))) npos.le
  apply le_trans _ (show t.spanNorm / n * t.s.I.ell ≤ t.spanNorm / n by
    exact mul_le_of_le_one_right pos t.s.ell_lt.le)
  apply mul_le_mul_of_nonneg_right _ t.s.ell_pos.le
  rw [sub_le_iff_le_add, ← min_add_add_left]
  apply min_le_min (by simpa using pos)
  rw [spanNorm, div_right_comm _ (z.n:ℝˢ), ← add_div, ← max_add_add_left]
  exact div_le_div_of_nonneg_right
    (max_le_max (hw.trans_eq (add_comm ..))
      (le_add_of_nonneg_left (div_nonneg (by (suffices q0 : ∀ (capture : Stamp) (capture_1 : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real
                                                (@AddZero.toZero Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddCommMonoid.toAddMonoid Real (@Semiring.toAddCommMonoid Real (@Ring.toSemiring Real
                                                (@DivisionRing.toRing Real (@Field.toDivisionRing Real Real.instField)))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast
                                                (Stamp.m capture capture_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 have q7 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (span t)) 1
                                                 have q22 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                   have q20 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 t.s q2) => have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (Slot.m._proof_1 t.s z.n) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                                                   have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (span t) _ (fun i => Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :);
                                                   have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (span t)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
                                                   (span t)) _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11
                                                   (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (span t) + 1) _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i)) + 1) q6
                                                   (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)
                                                   (q4 q15) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q20 :)
                                                 exact Transfer.doneClose _ _ q22); intro capture capture); positivity) npos.le)))
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Hy ℝ) := hnatCast z.n
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q3)
         have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
         exact Classical.byContradiction q8))

variable [Pages z]

omit [Pages z] in
lemma legal_vol_row (a : Stencil) :
    Legal (fun i => (z.B * z.unit) * z.G.res (t.out a i).mu * t.weight a i) :=
  (show ∀ m : a.I → z.G.R, Legal m →
    Legal (fun i => (z.B * z.unit) * m i * t.weight a i) by intros; (rename_i p4_1 p4_2 p4_3; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto
                                                                       (Params.B z.toParams * Chassis.unit z.toChassis) J)) (Plot.app (‹Legal p4_2› J) ‹Plot x›))) (Plot.app (legal_weight t a J) ‹Plot x›)))
    _ (t.legal_out_mu a)

set_option maxHeartbeats 4000000 in
lemma width [z.G.Small (p.low hn).I] [z.G.Small (p.high hn).I] (mod : z.G.Mod n)
    (hz : Thin z) :
    t.vol (p.high hn) - t.vol (p.low hn) ≤
      (z.B * z.unit) * (z.G.res t.spanNorm / z.G.res n) := by
  rw [t.vol_formula _ hz,t.vol_formula _ hz]
  refine le_trans (Scale.sum_sub (t.legal_vol_row (p.high hn)) (t.legal_vol_row (p.low hn))).ge ?_
  let c := (z.B * z.unit) * (z.G.res t.spanNorm / z.G.res n)
  have e : Scale.sum (fun i => c * t.weight (p.high hn) i) = c := by
    rw [Scale.sum_mul c (t.legal_weight _), t.weight_sum, mul_one]
  refine le_trans (Scale.sum_mono ?_ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto c J)) (Plot.app (legal_weight t (Profile.high p hn) J) ‹Plot x›)) ?_) e.le
  · exact (show ∀ f g : (p.high hn).I → z.G.R, Legal f → Legal g →
        Legal (fun i => f i - g i) by intros; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (‹Legal p4_5› J) ‹Plot x›)) (Plot.app
          (‹Legal p4_6› J) ‹Plot x›)))
      _ _ (t.legal_vol_row _) (t.legal_vol_row (p.low hn))
  · intro i
    rw [show t.weight (p.low hn) i = t.weight (p.high hn) i from rfl,
      ← sub_mul, ← mul_sub]
    apply mul_le_mul_of_nonneg_right _ (t.weight_nonneg ..)
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toSettings
                                        let q3 := q2.G
                                        let q4 := q2.bar
                                        let q5 := Scale.res q3 q4
                                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                        let q9 := Scale.v q3
                                        let q10 := Tropic.Step.one q8
                                        have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q4 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                        let q12 := Scale.v q2.r
                                        have q13 := Tropic.Step.cmp_link q8 q12 q4 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                        let q14 := Scale.R.val q5
                                        let q15 := q4 - q14
                                        let q16 := Scale.v q2.h
                                        let q17 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q4) fun h => q16)) (Tropic.fork q8 5
                                          (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q16) fun h => q9) (Tropic.fork q8 6 (fun h => Tropic.Step.cost q8 q9) fun h => q14)) }
                                        have q18 := Tropic.spot_intro q8 q17 4 (Tropic.Step.cost q8 q16) 7 rfl rfl
                                        let q19 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q12 q16) q9
                                        have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q19)
                                        have q21 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q20)
                                        have q22 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q16 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                        let q23 := Tropic.Step.two q8
                                        have q24 := Tropic.Mag.weak q8 q17 q19 q23 q16 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q8 q17 3 q16 7 rfl rfl) (Tropic.Step.cost q8 q16) (Tropic.Pack.spot (Nat.pow 7 4)) q18
                                          (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q8 q19)
                                        have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q10 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q24)
                                        have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                          (@Settings.on_h q2))) q13 _ q25 (@Tropic.checked q8 q17 _ 7 rfl rfl)
                                        have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q17 1 q10 7 rfl rfl)
                                        have q28 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q17 6 _ 7 rfl rfl) (@Tropic.Mag.rightMark q8 q19 _ q9 (Tropic.Mag.rootMark q8 q19))
                                        have q29 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q9 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                        have q30 := Tropic.spot_intro q8 q17 6 (Tropic.Step.cost q8 q9) 7 rfl rfl
                                        have q31 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q17 5 q9 7 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q8 q19)
                                        have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q27) _ (Tropic.Mag.plus _ _ _ _ q28 _ q31)
                                        have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q9 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                          (@Settings.on_h q2))) q13 _ q32 (@Tropic.checked q8 q17 _ 7 rfl rfl)
                                        have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q10 7 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                          (Tropic.Mag.leftMark _ _ _ _ q20)
                                        have q35 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) 7 rfl rfl
                                        have q38 := fun (q6 : ¬Tropic.Cmp q8 q9 q4 q10) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q10 7 rfl rfl) _ _
                                          (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) q6 q13 _ q34 q35 :); have q37 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q33) q36 :); (Tropic.Mag.finish _ _ q37 :)
                                        have q39 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q38)
                                        have q40 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q15) (@Iff.refl _) q39
                                        have q48 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                        have q49 := @Iff.mp (0 < q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q4) q48
                                        have q55 := fun (q1 : ¬0 ≤ q5) => have q43 := (fun (q42 : Tropic.Good q8 true false q14) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q5) q42) :); have q44 := (Tropic.Lin.ofGood q8 q17 true q4 true q14
                                          (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q8 q17 7 q14 7 rfl rfl) (Tropic.Step.sign_cover _ _ q43) :); have q51 := (fun (q41 : ¬Tropic.Promo q8 true q4 q15) =>
                                          have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q15 7 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) q44
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q4 _ (@Tropic.Lin.radd q8 q17 q15 _
                                          (@Tropic.spot_intro q8 q17 0 q15 7 rfl rfl) q14 _ (@Tropic.spot_intro q8 q17 7 q14 7 rfl rfl) q4 _ (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) (@Tropic.Op.subRow q8 q4 q14))) _ q46 :);
                                          (Tropic.Lin.finish q8 q17 true q4 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 7 0))))) q47 0 (@Tropic.checked q8 q17 _ 7 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :);
                                          have q53 := (Tropic.Step.cmp_link _ q23 _ _ q52 (Tropic.Step.cmp_z _ _ _ _ q11) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                          (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q40 q53 _ (@Tropic.Mag.plus q8 q17 q9 _ (@Tropic.Mag.strong q8 q17 q9 _ q10 _ (Tropic.spot_intro q8 q17 1 q10 7 rfl rfl) q4 _
                                          (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) q11 q13) _ (@Tropic.Mag.weak q8 q17 q9 q23 q4 _ (Tropic.spot_intro q8 q17 2 q4 7 rfl rfl) q15 _ (Tropic.spot_intro q8 q17 0 q15 7 rfl rfl) q52
                                          (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :)
                                        exact Classical.byContradiction q55)) z.unit_nonneg)
    have g : z.Live (t.out (p.high hn) i) := t.cut_live _
    have f : z.Live (t.out (p.low hn) i) := t.cut_live _
    have n1 : (1 : ℝˢ) ≤ n := by (suffices q0 : ∀ {n : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) n → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1)
                                    (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast n) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                                       (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i))
                                       (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                       (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                       (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ hn _ q6 q16 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                     exact Transfer.doneClose _ _ q19); rename_i qc1 qc0; clear n hn width qc1 qc0 mod c e i g f; intro n hn); exact_mod_cast hn
    have aux {x y c : ℝˢ} (hx : z.G.Mod x) (hy : z.G.Mod y) (hc : z.G.Mod c)
        (h : x-y ≤ c / n) : z.G.res x - z.G.res y ≤ z.G.res c / z.G.res n := by
      rw [← Scale.res_sub hx hy, ← Scale.res_div hc mod (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := q2.G
                                                             let q5 := Scale.v q3
                                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                             let q9 := Tropic.Step.one q8
                                                             have q12 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => hnatCast n) (Tropic.fork q8 1 (fun h => q9) fun h => Tropic.Op.sub q8 q9 (hnatCast n)) }) 0
                                                               (hnatCast n) 7 rfl rfl
                                                             have q13 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => hnatCast n) (Tropic.fork q8 1 (fun h => q9) fun h => Tropic.Op.sub q8 q9 (hnatCast n)) }) 2
                                                               (Tropic.Op.sub q8 q9 (hnatCast n)) 7 rfl rfl
                                                             have q14 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast n)) (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 (hnatCast n))) (Tropic.Op.leSub q8 q9 (hnatCast n)) n1
                                                             have q18 := fun (q11 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q9 (hnatCast n)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 q14) :);
                                                               have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q9 _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 2 _ 7 rfl rfl) _ _
                                                               (@Tropic.spot_intro q8 _ 0 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q8 _ 1 q9 7 rfl rfl) (@Tropic.Op.subRow q8 q9 _))) _ q15 :);
                                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q8 _ 1 q9 7 rfl rfl) _ q16 0 (@Tropic.checked q8 _ _ 7 rfl rfl) (Tropic.Step.pos_one q8) :)
                                                             have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             let q20 := q2.bar
                                                             have q21 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q20 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q22 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q20 q9 (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q21)
                                                             have q23 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q22
                                                             have q25 := fun (q1 : ¬¬Scale.Tiny q3 (hnatCast n)) => have q6 := (fun (q4 : ¬¬Grow q5 1 (hnatCast n)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q10 := (@Iff.mp _
                                                               (¬Tropic.Cmp q8 q5 q9 (hnatCast n)) (@Iff.refl _) (Classical.byContradiction q6) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                               (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q10 q23 _ (@Tropic.Mag.weak q8 _ q5 _ q9 _ (@Tropic.spot_intro q8 _ 1 q9 7 rfl rfl) _ _ q12 (Classical.byContradiction q18) q22
                                                               (@Tropic.Mag.twoMark q8 q5)) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                                             exact Classical.byContradiction q25)),
        Scale.res_le_iff (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toSettings
                              have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := q2.bar
                              let q7 := Tropic.Step.one q5
                              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                              have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                              let q11 := Tropic.Step.two q5
                              have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x - y) (Tropic.fork q5 2 (fun h => y) fun h => x) }) 1 (x - y) 7 rfl rfl
                              have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x - y) (Tropic.fork q5 2 (fun h => y) fun h => x) }) 2 y 7 rfl rfl
                              have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x - y) (Tropic.fork q5 2 (fun h => y) fun h => x) }) 3 x 7 rfl rfl
                              have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q5 x y)
                              have q16 := Tropic.Lin.ofZero _ _ false (x - y) _ (Tropic.Lin.rzNeg _ _ _ q15)
                              have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x - y) (Tropic.fork q5 2 (fun h => y) fun h => x) }) 0 q7 7 rfl rfl
                              have q28 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => x - y) (Tropic.fork q5 2 (fun h => y) fun h => x) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                              have q30 := fun (q1 : ¬Scale.Mod q2.G (x - y)) => have q20 := (fun (q17 : Tropic.Cmp q5 q11 (x - y) x) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ x _ q14 q7 _
                                (@Tropic.spot_intro q5 _ 0 q7 7 rfl rfl) hx (@Tropic.Step.cmp_link q5 q11 _ x q17 (@Tropic.Step.cmp_z q5 _ _ q7 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q11 _ _ q12 x _ q14 q17
                                (@Tropic.Step.cmp_z q5 _ _ q7 q1) (@Tropic.Mag.twoMark q5 _)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q7 7 rfl rfl) _ _ q12 q1 q9 _ q18
                                (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q10 : ¬Tropic.Cmp q5 q11 (x - y) y) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q20) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :); (Tropic.Lin.finish _ _ _ _ true _
                                (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q5 _ _ q7 q1) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q23) (@Tropic.Step.cmp_z q5 _ _ q7 q1) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q25 hy q24 (Tropic.Mag.rootMark q5 (Scale.v q2.G)) :);
                                have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ q11 _ _ q12 y _ q13 (Classical.byContradiction q23) (@Tropic.Step.cmp_z q5 _ _ q7 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q12 q1 q9 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                              exact Classical.byContradiction q30)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toSettings
                                                                         let q3 := q2.G
                                                                         let q4 : (Hy ℝ) := hnatCast n
                                                                         let q5 := c / q4
                                                                         have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                         let q9 := q2.bar
                                                                         let q10 := Tropic.Step.one q8
                                                                         have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                         have q12 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q9 q10 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                         let q14 := Tropic.Op.inv q8 q4
                                                                         let q17 := Scale.v q3
                                                                         let q19 := Tropic.Op.sub q8 q10 q4
                                                                         let q20 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q5) fun h => q4)) (Tropic.fork q8 3
                                                                           (fun h => q14) (Tropic.fork q8 4 (fun h => c) fun h => q19)) }
                                                                         have q30 := @Iff.mp (1 ≤ q4) (Tropic.Good q8 true true q19) (Tropic.Op.leSub q8 q10 q4) n1
                                                                         have q31 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q20 5 q19 13 rfl rfl) q30
                                                                         have q35 := fun (q28 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q10 q4) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                           (Tropic.spot_intro q8 q20 2 q4 13 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus q8 q20 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q29
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q10 _ (@Tropic.Lin.radd q8 q20 q19 _
                                                                           (@Tropic.spot_intro q8 q20 5 q19 13 rfl rfl) q4 _ (Tropic.spot_intro q8 q20 2 q4 13 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 0 q10 13 rfl rfl)
                                                                           (@Tropic.Op.subRow q8 q10 q4))) _ q32 :); (Tropic.Lin.finish q8 q20 true q10 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q8 q20 0 q10 13 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                                                                                        (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q33 0
                                                                                                                        (@Tropic.checked q8 q20 _ 13 rfl rfl) (Tropic.Step.pos_one q8) :)
                                                                         have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q4 13 rfl rfl) (Classical.byContradiction q35) q12
                                                                           (Tropic.Mag.twoMark q8 q17)
                                                                         have q38 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                           (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
                                                                         have q40 := fun (q1 : ¬Scale.Mod q3 q5) => have q18 := (fun (q13 : Tropic.Good q8 false false q4) => have q15 := (Iff.mpr
                                                                           (Tropic.Step.inv_good q8 q4 q14 rfl false false) q13 :); have q16 := (Tropic.Step.prod_right _ c _ q5 (Tropic.Op.divRow q8 c q4) q15 :);
                                                                           (Tropic.Step.cmp_z q8 q17 q5 q10 q1 q16 :) :); have q21 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 2 q4 13 rfl rfl) _ _
                                                                           (Tropic.spot_intro q8 q20 3 q14 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14) q18 :); have q22 := (Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q21) :);
                                                                           have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q10 13 rfl rfl))) _ q22 :); have q26 := (fun
                                                                           (q24 : Tropic.Good q8 false false c) => have q25 := (Tropic.Step.prod_left q8 c q14 q5 (Tropic.Op.divRow q8 c q4) q24 :);
                                                                           (Tropic.Step.cmp_z q8 q17 q5 q10 q1 q25 :) :); have q27 := (Tropic.Mag.weak q8 q20 q17 q17 c (Tropic.Pack.spot (Nat.pow 13 4))
                                                                           (Tropic.spot_intro q8 q20 4 c 13 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q8 q20 0 q10 13 rfl rfl) hc q26 (Tropic.Mag.rootMark q8 q17) :);
                                                                           have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 q17 _ (@Tropic.Mag.ofMul q8 q20 c _ (@Tropic.spot_intro q8 q20 4 c 13 rfl rfl) q14 _
                                                                           (Tropic.spot_intro q8 q20 3 q14 13 rfl rfl) q5 _ (@Tropic.spot_intro q8 q20 1 q5 13 rfl rfl) (Tropic.Op.divRow q8 c q4) (@Tropic.Step.cmp_z q8 q17 q5 q10 q1))) _
                                                                           (Tropic.Mag.plus _ _ _ _ q27 _ q36) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 13 rfl rfl) _ _
                                                                           (Tropic.spot_intro q8 q20 1 q5 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q23 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                         exact Classical.byContradiction q40))]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toSettings
       let q3 := Scale.v q2.G
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.two q6
       let q8 := x - y - c / hnatCast n
       let q9 := max q8 0
       let q10 := Tropic.Op.sub q6 q9 q8
       let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) fun h =>
         Tropic.Step.zero q6)) }
       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))
       have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
       have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
       have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
       have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
       have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
       have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
       let q27 := Tropic.Step.one q6
       have q29 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
       let q30 := q2.bar
       have q31 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q30 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q32 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q30 q27 (And.left q29) (Tropic.Step.cmp_z _ _ _ _ q31)
       have q55 := fun (q1 : ¬AlmostLE q3 (x - y) (c / hnatCast n)) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q28) q32 :); have q40 := (fun (q34 : ¬Tropic.Good q6 false false q10) => have q35 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q34 :); have q36 := (Tropic.Lin.ofGood _ _ false q9 true _ _
         (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 3))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
         (@Tropic.Op.subRow q6 q9 _))) _ q37 :); (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 3))))) q38 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q33 :) :); have q42 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q33 (Classical.byContradiction q40) :);
         have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q42 :); have q47 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q24 (Tropic.Pack.spot (Nat.pow 11 0)) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q6 q11 _ q9 _ (@Tropic.Lin.rzNeg q6 q11 _ q12)) _ q44 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q45 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q33 :) :); have q50 := (fun
         (q22 : Tropic.Good q6 true false q8) => have q48 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ _) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q33 q48 :) :); have q52 := (fun
         (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19
         (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
         (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
         (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q33 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53 (Classical.byContradiction q40) :)
       exact Classical.byContradiction q55)
    exact aux (by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _ _ _
                   let q2 := z.toParams
                   let q3 := q2.toSettings
                   let q4 := q3.G
                   let q5 := out t (Profile.high p hn) i
                   have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                   let q9 := Scale.v (Params.d q2)
                   let q10 := q3.bar
                   let q11 := Tropic.Step.one q8
                   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                   let q13 := Scale.v q3.r
                   have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                   let q16 := Slot.t q5
                   let q17 := Tropic.Step.zero q8
                   have q19 := fun (q15 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5) (Tropic.Step.of_zero q8 q16 true q15)
                   let q21 := HB.ell (Slot.I q5)
                   have q23 := fun (q20 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5)) (Tropic.Step.of_zero q8 q21 true q20)
                   let q24 := q16 * Slot.ell q5
                   let q25 := Params.slotCap q2
                   let q26 := Params.floorWide q2
                   let q27 := Scale.v q3.h
                   let q28 := Scale.v q4
                   let q29 := Tropic.Op.sub q8 q16 q25
                   let q30 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q24) (Tropic.fork q8 2 (fun h => q16) fun h => q21)) (Tropic.fork q8 5
                                                      (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q25) fun h => q25) (Tropic.fork q8 6 (fun h => q26) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 11 (Tropic.fork q8 9
                     (Tropic.fork q8 8 (fun h => q9) fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 10 (fun h => q10) fun h => q27)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q27) fun h => q28) (Tropic.fork q8 14
                     (fun h => Tropic.Step.cost q8 q28) (Tropic.fork q8 15 (fun h => q29) fun h => Tropic.Op.sub q8 q11 q21)))) }
                   have q31 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q24)
                     (Tropic.Step.prod_nz q8 q16 q21 q24 rfl q19 q23)
                   let q32 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27
                   have q33 := Tropic.Mag.leftMark q8 q32 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27 (Tropic.Mag.rootMark q8 q32)
                   have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                   have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                   have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 4 _ 13 rfl rfl) q35
                   have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q31) _ q36
                   let q38 := Scale.v q3.u
                   have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                   have q40 := Tropic.spot_intro q8 q30 4 (Tropic.Step.cost q8 q25) 13 rfl rfl
                   let q41 := Tropic.Step.two q8
                   have q42 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q8 q32)
                   have q45 := @Iff.mp _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 q16 q25) (@And.right _ _ (@And.right _ _ g))
                   have q46 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q45
                   have q50 := fun (q43 : ¬Tropic.Promo q8 true q16 q25) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 13 5))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q16 _ (@Tropic.Lin.radd q8 q30 q29 _
                     (@Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q25 _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (@Tropic.Op.subRow q8 q16 q25))) _ q47 :);
                     (Tropic.Lin.finish q8 q30 true q16 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
                        (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 13 15))))) q48 0 (@Tropic.checked q8 q30 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5)) :)
                   have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                   have q52 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q51 q19 (Tropic.Mag.twoMark q8 q32)
                   have q54 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) q11 _
                     (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (@Tropic.Op.subRow q8 q11 q21)))
                   have q58 := fun (q56 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q8 q21 q11) (Slot.ell_lt q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q21)
                     (@Tropic.Step.sign_cover q8 _ q56))
                   have q59 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) (Classical.byContradiction q58)
                   have q62 := fun (q53 : ¬Tropic.Cmp q8 q41 q21 q11) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q53 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 13 0))) q55 (Tropic.Pack.spot (Nat.pow 13 16)) q59 :); (Tropic.Lin.finish q8 q30 true q21 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                          (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0 (@Tropic.checked q8 q30 _ 13 rfl rfl) (@Iff.mp _ _
                     (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5))) :)
                   have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (Classical.byContradiction q62) q23 (Tropic.Mag.twoMark q8 q32)
                   have q64 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q52 _ q63)
                   have q65 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                   have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q26 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                   have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl)
                   have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q26 q34)
                   have q70 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q26 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                   have q71 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q8 q32)
                   have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q69 _ q71)
                   have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) q67 q14 _ q72 (@Tropic.checked q8 q30 _ 13 rfl rfl)
                   have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q9 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                   have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q9 (Tropic.Mag.leftMark _ _ _ _ q33))
                   have q76 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q9 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                   have q77 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q8 q32)
                   have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q75 _ q77)
                   have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) q74 q14 _ q78 (@Tropic.checked q8 q30 _ 13 rfl rfl)
                   have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q27 (Tropic.Mag.rootMark q8 q32))
                   have q83 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q27 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                   have q84 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q27) (Tropic.Step.cmp_z _ _ _ _ q83)
                     (Tropic.Mag.twoMark q8 q32)
                   have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q82 _ q84)
                   have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))) q14 _ q85
                     (@Tropic.checked q8 q30 _ 13 rfl rfl)
                   have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                   have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) q87
                   have q89 := @Iff.mp _ (¬Tropic.Cmp q8 q27 q28 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                   have q90 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q28) (Tropic.Step.cmp_z _ _ _ _ q89)
                     (Tropic.Mag.twoMark q8 q32)
                   have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q88 _ q90)
                   have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q14 _ q91
                     (@Tropic.checked q8 q30 _ 13 rfl rfl)
                   have q94 := fun (q1 : ¬Scale.Mod q4 (Slot.mu q5)) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl) q1 q14 _
                     (Tropic.Mag.plus _ _ _ _ q37 _ q64) q65 :); have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q73) q79 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80 (@Tropic.Mag.forceOut q8 q30 q32 q9 q11 _
                     (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q8 q30 q32 q13 q10 _ (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q11 _
                     (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 q32 _ q13 q33)) (@Tropic.checked q8 q30 _ 13 rfl rfl)) :); have q93 := (Tropic.Mag.joinOut _ _ _ _
                     (Tropic.Mag.joinOut _ _ _ _ q81 q86) q92 :); (Tropic.Mag.finish _ _ q93 :)
                   exact Classical.byContradiction q94)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _ _ _
                                                              let q2 := z.toParams
                                                              let q3 := q2.toSettings
                                                              let q4 := q3.G
                                                              let q5 := out t (Profile.low p hn) i
                                                              have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                              let q9 := Scale.v (Params.d q2)
                                                              let q10 := q3.bar
                                                              let q11 := Tropic.Step.one q8
                                                              have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                              let q13 := Scale.v q3.r
                                                              have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                              let q16 := Slot.t q5
                                                              let q17 := Tropic.Step.zero q8
                                                              have q19 := fun (q15 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5)
                                                                (Tropic.Step.of_zero q8 q16 true q15)
                                                              let q21 := HB.ell (Slot.I q5)
                                                              have q23 := fun (q20 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5))
                                                                (Tropic.Step.of_zero q8 q21 true q20)
                                                              let q24 := q16 * Slot.ell q5
                                                              let q25 := Params.slotCap q2
                                                              let q26 := Params.floorWide q2
                                                              let q27 := Scale.v q3.h
                                                              let q28 := Scale.v q4
                                                              let q29 := Tropic.Op.sub q8 q16 q25
                                                              let q30 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q24) (Tropic.fork q8 2
                                                                                                 (fun h => q16) fun h => q21)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q25) fun h => q25) (Tropic.fork q8 6 (fun h =>
                                                                                                 q26) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q9) fun h => Tropic.Step.cost q8 q9)
                                                                (Tropic.fork q8 10 (fun h => q10) fun h => q27)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q27) fun h => q28) (Tropic.fork q8 14 (fun h =>
                                                                Tropic.Step.cost q8 q28) (Tropic.fork q8 15 (fun h => q29) fun h => Tropic.Op.sub q8 q11 q21)))) }
                                                              have q31 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl)
                                                                (@Eq.refl (NSA.Obj.El (fixed ℝ)) q24) (Tropic.Step.prod_nz q8 q16 q21 q24 rfl q19 q23)
                                                              let q32 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27
                                                              have q33 := Tropic.Mag.leftMark q8 q32 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27 (Tropic.Mag.rootMark q8 q32)
                                                              have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                              have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                                              have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 4 _ 13 rfl rfl) q35
                                                              have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q31) _ q36
                                                              let q38 := Scale.v q3.u
                                                              have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                              have q40 := Tropic.spot_intro q8 q30 4 (Tropic.Step.cost q8 q25) 13 rfl rfl
                                                              let q41 := Tropic.Step.two q8
                                                              have q42 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                                (Tropic.Mag.twoMark q8 q32)
                                                              have q45 := @Iff.mp _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 q16 q25) (@And.right _ _ (@And.right _ _ f))
                                                              have q46 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q45
                                                              have q50 := fun (q43 : ¬Tropic.Promo q8 true q16 q25) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q43 :);
                                                                have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q46 :);
                                                                have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q16 _ (@Tropic.Lin.radd q8 q30 q29 _ (@Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q25 _
                                                                (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (@Tropic.Op.subRow q8 q16 q25))) _ q47 :);
                                                                (Tropic.Lin.finish q8 q30 true q16 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q48 0 (@Tropic.checked q8 q30 _ 13 rfl rfl) (@Iff.mp _ _
                                                                (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5)) :)
                                                              have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                                              have q52 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q51 q19 (Tropic.Mag.twoMark q8 q32)
                                                              have q54 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) q21 _
                                                                (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) q11 _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (@Tropic.Op.subRow q8 q11 q21)))
                                                              have q58 := fun (q56 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q8 q21 q11) (Slot.ell_lt q5) (@Iff.mpr _ _
                                                                (@Tropic.Op.leSub q8 q11 q21) (@Tropic.Step.sign_cover q8 _ q56))
                                                              have q59 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) (Classical.byContradiction q58)
                                                              have q62 := fun (q53 : ¬Tropic.Cmp q8 q41 q21 q11) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q53 :);
                                                                have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q55 (Tropic.Pack.spot (Nat.pow 13 16)) q59 :);
                                                                (Tropic.Lin.finish q8 q30 true q21 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0 (@Tropic.checked q8 q30 _ 13 rfl rfl)
                                                                   (@Iff.mp _ _ (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5))) :)
                                                              have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (Classical.byContradiction q62) q23
                                                                (Tropic.Mag.twoMark q8 q32)
                                                              have q64 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q52 _ q63)
                                                              have q65 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                              have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q26 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                              have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl)
                                                              have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q26 q34)
                                                              have q70 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q26 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                              have q71 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q26)
                                                                (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q8 q32)
                                                              have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q69 _ q71)
                                                              have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) q67 q14 _ q72
                                                                (@Tropic.checked q8 q30 _ 13 rfl rfl)
                                                              have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q9 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                              have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q9 (Tropic.Mag.leftMark _ _ _ _ q33))
                                                              have q76 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q9 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                              have q77 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q9)
                                                                (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q8 q32)
                                                              have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q75 _ q77)
                                                              have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) q74 q14 _ q78
                                                                (@Tropic.checked q8 q30 _ 13 rfl rfl)
                                                              have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q27 (Tropic.Mag.rootMark q8 q32))
                                                              have q83 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q27 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                                                              have q84 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q27)
                                                                (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q8 q32)
                                                              have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q82 _ q84)
                                                              have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                (@And.right _ _ q6))) q14 _ q85 (@Tropic.checked q8 q30 _ 13 rfl rfl)
                                                              have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                                              have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) q87
                                                              have q89 := @Iff.mp _ (¬Tropic.Cmp q8 q27 q28 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                                                              have q90 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q28)
                                                                (Tropic.Step.cmp_z _ _ _ _ q89) (Tropic.Mag.twoMark q8 q32)
                                                              have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q88 _ q90)
                                                              have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.right _ _ (@And.right _ _ q6))) q14 _ q91 (@Tropic.checked q8 q30 _ 13 rfl rfl)
                                                              have q94 := fun (q1 : ¬Scale.Mod q4 (Slot.mu q5)) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _
                                                                (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q37 _ q64) q65 :); have q80 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q66 q73) q79 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80 (@Tropic.Mag.forceOut q8 q30 q32 q9 q11 _
                                                                (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q8 q30 q32 q13 q10 _
                                                                (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q11 _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                (@Tropic.Mag.rightMark q8 q32 _ q13 q33)) (@Tropic.checked q8 q30 _ 13 rfl rfl)) :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q86) q92 :);
                                                                (Tropic.Mag.finish _ _ q93 :)
                                                              exact Classical.byContradiction q94)) t.norm_mod (t.mu_width p hn i)

private lemma big {G : Scale} (x : G.R) :
    ∃ n : ℕˢ, 0 < n ∧ G.Mod n ∧ x ≤ G.res n := by
  obtain ⟨n,hn,l,u⟩ : ∃ n : ℕˢ, 0 < n ∧ x.val ≤ n ∧ (n:ℝˢ) ≤ max x.val 1 + 1 := by
    generalize x.val = y
    (suffices q0 : ∀ (y : ℝ), ∃ n, 0 < n ∧ y ≤ Nat.cast n ∧ Nat.cast n ≤ max y 1 + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q25 := (fun (q4 : NSA.Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℕ 0) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q4 _ q6 q8 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q2 (q5.run i))
          (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q6 (@Transfer.Prog.models_empty q5.stage) q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q6 i)) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q6 i)) (@Transfer.Prog.models_empty q5.stage) q13 :); have q17 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q5.stage ℝ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax y 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (max y 1) _ (fun i => max (q2 (q5.run i)) 1) (@Transfer.Prog.models_empty q5.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q5.stage ℝ 1) :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (max y 1) 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max y 1 + 1) _ (fun i => max (q2
          (q5.run i)) 1 + 1) q16 q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); (Transfer.tr_and _ _ _ _ q10 (Transfer.tr_and _ _ _ _ q15 q23) :) :); have q26 := (Transfer.tr_ex _ _ (fun n =>
          0 < n ∧ y ≤ hnatCast n ∧ hnatCast n ≤ max y 1 + 1) (fun i n => 0 < n ∧ q2 i ≤ Nat.cast n ∧ Nat.cast n ≤ max (q2 i) 1 + 1) (@Transfer.tr_std q1 Type ℕ) q25 :); have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) =>
          q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :)
        exact Transfer.doneClose _ _ q31); clear y; intro y)
    exact ⟨_, Nat.ceil_pos.mpr (lt_max_of_lt_right zero_lt_one),
      le_trans (le_max_left ..) (Nat.le_ceil (max y 1)),
      (Nat.ceil_lt_add_one (le_max_of_le_right zero_le_one)).le⟩
  have mod : G.Mod n := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Hy ℝ) := hnatCast n
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                            let q10 := max (Scale.R.val x) 1
                            let q11 := Tropic.Op.sub q5 q10 q6
                            let q12 := Tropic.Op.sub q5 q10 (Scale.R.val x)
                            let q13 := Tropic.Op.sub q5 q2 (q10 + 1)
                            let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val x) fun h => q11)) (Tropic.fork q5 5
                              (Tropic.fork q5 4 (fun h => q12) fun h => q10) (Tropic.fork q5 6 (fun h => q10 + 1) fun h => q13)) }
                            have q15 := Tropic.spot_intro q5 q14 2 (Scale.R.val x) 15 rfl rfl
                            have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q14 5 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 (Scale.R.val x))
                            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q6)
                            have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
                            have q21 := fun (q19 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q19)
                            have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (Classical.byContradiction q21)
                            have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) (Tropic.Pack.spot (Nat.pow 15 0)) q22
                            let q26 := Tropic.Step.two q5
                            have q27 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q10 _ (Tropic.spot_intro q5 q14 5 q10 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _
                              (@Tropic.spot_intro q5 q14 6 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 7 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 15 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                            have q35 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q2 (q10 + 1)) u
                            have q36 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q14 7 q13 15 rfl rfl) q35
                            have q58 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                            have q60 := fun (q1 : ¬Scale.Mod G q2) => have q30 := (fun (q28 : Tropic.Cmp q5 q26 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q14 _ q26 q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q28
                              (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q14 _ 15 rfl rfl)) :); have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q30 :);
                              have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q31 2 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q27) _ q32 :); have q40 := (fun
                              (q38 : Tropic.Good q5 true true q2) => have q39 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast n) q38 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q39 :) :); have q42 := (fun
                              (q25 : ¬Tropic.Cmp q5 q26 q2 q11) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q11 15 rfl rfl) q25 :); have q37 := (Tropic.Lin.plus q5 q14 true q2 (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 3))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q36 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 15 1))
                              (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))
                              (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) q40 :) :); have q44 := (fun (q24 : ¬Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42)
                              (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Op.maxComp q5 (Scale.R.val x) q6 q24) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :);
                              have q46 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) q45 :); have q51 := (fun (q48 : Tropic.Good q5 true true q11) => have q49 := (Tropic.Step.sign_zero _ q11
                              (Tropic.Op.maxY q5 (Scale.R.val x) q6) q48 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q49 :) :); have q53 := (fun
                              (q9 : ¬Tropic.Promo q5 true q11 (Scale.R.val x)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q9) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 4))) q46 :); (Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q47) 0
                              (@Tropic.checked q5 q14 _ 15 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42)
                              (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (@Scale.R.mod G x) (Tropic.Step.cmp_link _ q26 _ _ q54 q55)
                              (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q26 q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q11 _
                              (Tropic.spot_intro q5 q14 3 q11 15 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q26 q11 _
                              (Tropic.spot_intro q5 q14 3 q11 15 rfl rfl) _ _ q15 q54 q55 (@Tropic.Mag.twoMark q5 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _
                              (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                            exact Classical.byContradiction q60)
  exact ⟨n,hn,mod,by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast n
                      let q3 := Scale.res G q2
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Scale.R.val q3
                      let q7 := Tropic.Op.sub q5 (Scale.R.val x) q6
                      let q8 := Tropic.Op.sub q5 (Scale.R.val x) q2
                      let q9 := q2 - q6
                      let q10 := Tropic.Step.one q5
                      let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val x)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q8) fun h =>
                        q2) (Tropic.fork q5 5 (fun h => q9) fun h => q10)) }
                      have q12 := Tropic.spot_intro q5 q11 2 (Scale.R.val x) 13 rfl rfl
                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 13 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (Scale.R.val x) q6)
                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 13 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (Scale.R.val x) q2)
                      have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
                      have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                      have q17 := @Iff.mp _ (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 (Scale.R.val x) q2) l
                      have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q11 3 q8 13 rfl rfl) q17
                      let q23 := Tropic.Step.two q5
                      have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) mod)
                      have q45 := fun (q1 : ¬x ≤ q3) => have q22 := (fun (q20 : Tropic.Good q5 false false q7) => have q21 := (@Iff.mpr _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 (Scale.R.val x) q6)
                        (Tropic.Step.of_zero _ _ true q20) :); (q1 (Iff.mpr (@RTrop.le G x q3) q21) :) :); have q29 := (fun (q26 : Scale.R.val x = q6) => have q27 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                        (@Tropic.Op.eqSub q5 _ q6) q26) :); have q28 := (@Iff.mpr _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 (Scale.R.val x) q6) q27 :); (q1 (Iff.mpr (@RTrop.le G x q3) q28) :) :); have q30 := (Tropic.Op.impApp _ _
                        (@Scale.R.gap G x q3) (Iff.mpr (Iff.refl (¬Scale.R.val x = q6)) q29) :); have q32 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v G) q10 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val x - q6)) (@Iff.refl _) q30
                        (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl) (Classical.byContradiction q32)
                        (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q37 := (fun (q19 : Tropic.Promo q5 true q7 q9) => have q24 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q22 :);
                        have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 q9 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q22 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                        have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 q10 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                        (@Scale.res_approx G q2) mod)) q24 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) (@Tropic.checked q5 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofNotPromo q5 q11 q7 true q9
                        (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q11 5 q9 13 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus q5 q11 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q18 (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 13 5))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q16) _ q39 :); have q43 := (fun (q41 : Tropic.Good q5 true true q7) => have q42 := (Iff.mpr
                        (@RTrop.le G x q3) (@Iff.mpr _ _ (Tropic.Op.leSub q5 (Scale.R.val x) q6) q41) :); (q1 q42 :) :);
                        (Tropic.Lin.finish q5 q11 true q7 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                           (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q40 0
                           (@Tropic.checked q5 q11 _ 13 rfl rfl) q43 :)
                      exact Classical.byContradiction q45)⟩

lemma fine (hz : Thin z) {ε : z.G.R} (h : 0 < ε) :
    ∃ a b : Stencil, ∃ _ : z.G.Small a.I, ∃ _ : z.G.Small b.I,
      (∀ k, a.depth k ≤ p.target k) ∧ (∀ k, p.target k ≤ b.depth k) ∧
      t.vol b - t.vol a ≤ ε := by
  obtain ⟨k,g,l,v⟩ := big (z.B * z.unit * z.G.res t.spanNorm / ε)
  have n1 : (1 : ℝˢ) ≤ k := by (suffices q0 : ∀ (k : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) k → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1)
                                  (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast k) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q17 := (fun
                                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                                     (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i))
                                     (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                     (fun ρ => ℝ) (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                     (fun (q14 : ShelfModel.Sample) => q0 _ (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ g _ q6 q16 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                   exact Transfer.doneClose _ _ q19); clear k g l v; intro k g); exact_mod_cast g
  have pos : 0 < z.G.res k := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  let q3 : (Hy ℝ) := hnatCast k
                                  let q4 := Scale.res q2.G q3
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Scale.R.val q4
                                  let q9 := Tropic.Step.one q7
                                  let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q2.G 0) q8
                                  let q11 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q3 - q8) (Tropic.fork q7 1 (fun h => q9) fun h => q3)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q10)
                                    fun h => q8) (Tropic.fork q7 5 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q9 q3)) }
                                  have q12 := Tropic.spot_intro q7 q11 5 (Tropic.Step.zero q7) 11 rfl rfl
                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q8 11 rfl rfl) _ _ q12 (Tropic.Op.subRow q7 (Tropic.Step.zero q7) q8)
                                  have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q11 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q3 11 rfl rfl) (Tropic.Op.subRow q7 q3 q8)
                                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                  have q16 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                                  have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q12 q16)
                                  have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                                  let q35 := Tropic.Step.two q7
                                  have q37 := Tropic.spot_intro q7 q11 6 (Tropic.Op.sub q7 q9 q3) 11 rfl rfl
                                  have q38 := @Iff.mp (1 ≤ q3) (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 q3)) (Tropic.Op.leSub q7 q9 q3) n1
                                  have q42 := fun (q34 : ¬Tropic.Cmp q7 q35 q9 q3) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 2 q3 11 rfl rfl) q34 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q7 q11 _ q9 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 6 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q7 q11 2 q3 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q11 1 q9 11 rfl rfl)
                                    (@Tropic.Op.subRow q7 q9 q3))) _ q39 :); (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q11 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) q40 0 (@Tropic.checked q7 q11 _ 11 rfl rfl)
                                                                                (Tropic.Step.pos_one q7) :)
                                  have q43 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  let q44 := q2.bar
                                  have q45 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q44 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q46 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q44 q9 (And.left q43) (Tropic.Step.cmp_z _ _ _ _ q45)
                                  have q49 := fun (q33 : Tropic.Good q7 true true q3) => have q47 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast k) q33 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q46 q47 :)
                                  have q53 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q46
                                  have q54 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.G) q9 (q3 - q8)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q3) l)
                                  have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q3 11 rfl rfl) (Classical.byContradiction q42) q46 (Tropic.Mag.twoMark q7 (Scale.v q2.G))
                                  have q57 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 11 2)))))) 11 rfl rfl
                                  have q59 := fun (q1 : ¬0 < q4) => have q23 := (fun (q21 : ¬Tropic.Good q7 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ q4) (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q8) q21)) :);
                                    have q24 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q11 4 q8 11 rfl rfl) (Classical.byContradiction q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5))
                                    (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q10 _ q13) _ q25 :);
                                    have q28 := (fun (q19 : ¬Tropic.Good q7 true false q10) => Tropic.Lin.finish q7 q11 true q10 false (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q11 3 q10 11 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q26 0 (@Tropic.checked q7 q11 _ 11 rfl rfl) q19 :); have q30 := (fun (q18 : Tropic.Promo q7 false q3 q10) =>
                                    Tropic.Step.promo_sign _ _ _ _ q18 (Classical.byContradiction q28) :); have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 3 q10 11 rfl rfl) q30 :); have q51 := (fun
                                    (q5 : ¬Tropic.Promo q7 true q3 (q3 - q8)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                    (@Tropic.Lin.ofNotPromo q7 q11 q3 _ _ _ (@Tropic.spot_intro q7 q11 0 _ 11 rfl rfl) q5) :); (Tropic.Lin.finish q7 q11 true q3 true (Tropic.Pack.spot (Nat.pow 11 2))
                                    (@Tropic.spot_intro q7 _ 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                    (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q17 _ q32) 0 (@Tropic.checked q7 q11 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :);
                                    have q56 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q11 2 q3 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 0 (q3 - q8) 11 rfl rfl) q52 q53 (Tropic.Mag.twoMark q7 (Scale.v q2.G)) :);
                                    have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 0 (q3 - q8) 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q9 11 rfl rfl) q54 (Tropic.Step.cmp_link _ q35 _ _ q52 q53) _
                                    (Tropic.Mag.plus _ _ _ _ q55 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :)
                                  exact Classical.byContradiction q59)
  have la : z.G.Small (p.low g).I := Scale.small_hFin l
  have lb : z.G.Small (p.high g).I := Scale.small_hFin l
  refine ⟨_,_,la,lb,p.below g,p.above g,(t.width p g l hz).trans ?_⟩
  rwa [← mul_div_assoc, div_le_iff₀ pos, mul_comm ε, ← div_le_iff₀ h]
