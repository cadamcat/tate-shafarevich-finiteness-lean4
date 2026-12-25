-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Validity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}

namespace Market

/-- One-owner noninterference. -/
theorem Certified.persist (cj : M.Certified o j) (hg : B.Ok g) (hh : B.Ok h)
    (paid : j.parents.jobs ≤ g) (pg : g.On j.areaᶜ) (ph : h.On j.areaᶜ) :
    o.Vanish (M.delta (g ⊔ j.job) h - M.delta g h) := by
  have l := M.shrink (hg.sup cj.ok) hh le_sup_left
  have cap : M.cost j.localJob ≤ M.delta (g ⊔ h) j.job :=
    le_sub_iff_add_le'.mpr (M.triangle (hg.sup hh) cj.ok (Guard.on_sup.mpr ⟨pg,ph⟩))
  have u := M.shrink hg cj.ok paid
  have e : M.delta (g ⊔ h) j.job - M.delta g j.job =
      M.delta (g ⊔ j.job) h - M.delta g h := by
    unfold delta; rw [sup_right_comm]; ring
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := delta M (g ⊔ Owner.job j) h - delta M g h
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (delta M (g ⊔ h) (Owner.job j))
   let q6 := Scale.R.val (delta M g (Owner.job j))
   let q7 := Scale.R.val (M.cost (Owner.localJob j))
   let q8 := Tropic.Op.sub q4 q7 q5
   let q9 := Tropic.Op.sub q4 q6 (Scale.R.val (delta M (Board.jobs (Owner.parents j)) (Owner.job j)))
   let q10 := q5 - q6
   let q11 := Scale.R.val (delta M (g ⊔ Owner.job j) h) - Scale.R.val (delta M g h)
   let q12 := Tropic.Op.sub q4 q10 q11
   let q13 := Scale.R.val (delta M (Board.jobs (Owner.parents j)) (Owner.job j)) - q7
   let q14 := Scale.R.val o.unit
   let q15 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q9) fun h => Scale.R.val (delta M (Board.jobs
                                      (Owner.parents j)) (Owner.job j))))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q6) (Tropic.fork q4 6 (fun h => q10) fun h => q12)) (Tropic.fork q4 8 (fun h => q11) (Tropic.fork q4 9 (fun h => q13)
     fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 21 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q10 21 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
   have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.radd q4 q15 q13 _ (@Tropic.spot_intro q4 q15 9 q13 21 rfl rfl) q7 _ (@Tropic.spot_intro q4 q15 2 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 4 _ 21 rfl rfl)
     (@Tropic.Op.subRow q4 _ q7))
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q7 21 rfl rfl) (Tropic.Op.subRow q4 q7 q5)
   have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.radd q4 q15 q9 _ (@Tropic.spot_intro q4 q15 3 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 4 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 5 q6 21 rfl rfl)
     (@Tropic.Op.subRow q4 q6 _))
   have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   have q22 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q7 q5) (@Iff.mp _ _ (@RTrop.le G _ _) cap)
   have q23 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q15 0 q8 21 rfl rfl) q22
   have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q23
   have q25 := @Iff.mp _ (Tropic.Good q4 true true q9) (@Tropic.Op.leSub q4 q6 _) (@Iff.mp _ _ (@RTrop.le G _ _) u)
   have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q15 3 q9 21 rfl rfl) q25
   have q27 := @Iff.mp (Scale.R.val (delta M (g ⊔ h) (Owner.job j) - delta M g (Owner.job j)) = Scale.R.val q2) (Tropic.Good q4 false false q12) (Tropic.Op.eqSub q4 q10 q11) (@Iff.mp _ _ (@RTrop.eq G _ q2) e)
   have q28 := Tropic.Lin.ofGood q4 q15 true q11 true q12 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q15 7 q12 21 rfl rfl) (Tropic.Step.of_zero _ _ true q27)
   have q34 := fun (q32 : Tropic.Good q4 false false q14) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (Iff.mp (@RTrop.lt G 0 o.unit)
     (@Obs.pos G o)) (Tropic.Step.of_zero q4 q14 true q32)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v o.q) q14 q13) (@Iff.refl _) (fee cj)
   have q40 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) 21 rfl rfl
   have q51 := fun (q1 : ¬Obs.Vanish o q2) => have q31 := (fun (q30 : ¬Tropic.Cmp q4 (Scale.v o.q) q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 :);
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q11 21 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q4 (Scale.v o.q)) :); have q42 := (fun
     (q29 : Tropic.Promo q4 true q11 q13) => have q36 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (Tropic.Step.promo_cmp _ _ _ _ q29) q35 :); have q39 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
     (Tropic.spot_intro q4 q15 8 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q13 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q29) q35 (Tropic.Mag.twoMark q4 (Scale.v o.q)) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 9 q13 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 q14 21 rfl rfl) q37 q36 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofNotPromo q4 q15 q11 true q13
     (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q4 q15 9 q13 21 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q28 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 9))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q26 _ q44 :); have q49 := (fun (q46 : Tropic.Good q4 true false q11) => have q47 := (Tropic.Step.sign_zero _ _ q46
     (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) l)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 q47 :) :);
     (Tropic.Lin.finish q4 q15 true q11 false (Tropic.Pack.spot (Nat.pow 21 8)) (@Tropic.spot_intro _ _ 8 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q45) 0 (@Tropic.checked q4 q15 _ 21 rfl rfl) q49 :)
   exact Classical.byContradiction q51)

namespace Valid

/-- Persist a test across a board extension, if the test
doesn't use the new memory. -/
theorem persist (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (hg : B.Ok g) (pg : ∀ j : Owner s, j ∈ E → j ∉ D → g.On j.areaᶜ) :
    o.Vanish (M.delta E.jobs g - M.delta D.jobs g) := by
  have ok (r : Board s) (k : r ≤ E) := q.ok.down (Board.jobs_mono (sup_le l k))
  have e := sweep (law := by exact fun I => plot_fun (α := fun i => Obj.El (HFinset (owners s))) (β := fun i x => x ≤ E → Scale.R G) fun J r x a => plot_fun (α := fun i => x i ≤ E) (β := fun i x => Scale.R G) fun J_1 r x_1 a => Plot.app
                               (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (f := fun i y => pay M (Board.jobs (D ⊔ x (ieval r i)) ⊔ g) (Budget.Ok.sup (ok (x (ieval r i)) (x_1 i)) hg) - y) (Plot.app (α := fun i => Scale.R G)
    (β := fun i x => Scale.R G → Scale.R G) (Scale.legal_sub J_1) (x := fun i => pay M (Board.jobs (D ⊔ x (ieval r i)) ⊔ g) (Budget.Ok.sup (ok (x (ieval r i)) (x_1 i)) hg)) (Plot.app (α := fun i => Budget.Ok B (Board.jobs (D ⊔ x
    (ieval r i)) ⊔ g)) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Guard s) (β := fun i x => Budget.Ok B x → Scale.R G) (legal_pay M J_1) (x := fun i => Board.jobs (D ⊔ x (ieval r i)) ⊔ g) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
    (Type 1)) Transfer.Prog.empty (claims s)) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => @Finset.biUnion ρ.1.1.1.2 _
    (fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
    (GermKit.U.standard (Type 1)) Transfer.Prog.empty (owners s)) (claims s)) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union
    (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (owners s)) D) J_1) (Plot.app (α := fun i => Obj.El ↑J)
    (β := fun i x => Obj.El (HFinset (owners s))) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => Obj.El (HFinset (owners s))) ‹Plot (α := fun i => Obj.El (HFinset (owners s))) (S := internalSpace Dyn) x› J_1)
    (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1)))))) (legal_auto
                               (opack Owner.job) J_1)))) (legal_auto g J_1)))) (x := fun i => Budget.Ok.sup (ok (x (ieval r i)) (x_1 i)) hg) (plot_proof (p := fun i => Budget.Ok B (Board.jobs (D ⊔ x (ieval r i)) ⊔ g)) fun i => Budget.Ok.sup (ok (x (ieval r i)) (x_1 i)) hg))) (x := fun i => pay M (Board.jobs (D ⊔ x (ieval r i))) (ok (x (ieval r i)) (x_1 i))) (Plot.app (α := fun i => Budget.Ok B (Board.jobs (D ⊔ x (ieval r i)))) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Guard s) (β := fun i x => Budget.Ok B x → Scale.R G) (legal_pay M J_1) (x := fun i => Board.jobs (D ⊔ x (ieval r i))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => @Finset.biUnion ρ.1.1.1.2 _ (fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (owners s)) (claims s)) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (owners s)) D) J_1) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Obj.El (HFinset (owners s))) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => Obj.El (HFinset (owners s))) ‹Plot (α := fun i => Obj.El (HFinset (owners s))) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1)))))) (legal_auto (opack Owner.job) J_1)))) (x := fun i => ok (x (ieval r i)) (x_1 i)) (plot_proof (p := fun i => Budget.Ok B (Board.jobs (D ⊔ x (ieval r i)))) fun i => ok (x (ieval r i)) (x_1 i)))) o E q.light (opack Owner.level)
    (fun r k => M.pay _ ((ok r k).sup hg) - M.pay _ (ok r k)) (by
      intro r k j m n below above
      change o.Vanish (M.delta (D ⊔ (r ⊔ {j})).jobs g - M.delta (D ⊔ r).jobs g)
      rw [← sup_assoc]
      by_cases v : j ∈ D ⊔ r
      · rw [sup_eq_left.mpr (only_iff.mpr v),sub_self]; (set_option backward.isDefEq.respectTransparency false in
                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                         let qq5 := Scale.R.val o.unit
                                                         let qq6 := Tropic.Step.zero qq4
                                                         have qq10 := fun (qq8 : Tropic.Good qq4 false false qq5) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4 qq6 qq5)
                                                           (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero qq4 qq5 true qq8)
                                                         have qq12 := fun (qq1 : ¬Obs.Vanish o 0) => have qq7 := (fun (qq2 : ¬Tropic.Cmp qq4 (Scale.v o.q) qq5 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq2) :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq7) qq10 rfl :)
                                                         exact Classical.byContradiction qq12)
      simp only [show ∀ j : Owner s, opack Owner.level j = j.level by (suffices qqq0 : ∀ {s : Alphabet} (j : Alphabet.Owner s), (fun x => x.level) j = j.level from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let qq8 := owners s
                                                                          have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → Alphabet) (qq3 : Rep qq1 s qq2) => have qq28 := (fun (qq4 : Owner s)
                                                                            (qq5 : Reidx qq1) (qq6 : (i : ShelfModel.Sample) → Alphabet.Owner (qq2 (qq5.run i))) (qq7 : Rep qq5.stage qq4 qq6) => have qq9 := (@ieval._proof_1 qq8 (fixed ℕ)
                                                                            (opack Owner.level) qq4 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ qq8 _ (fun i => Alphabet.Owner (qq2
                                                                            (qq5.run i))) (@Transfer.Prog.models_empty qq5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                                            (@Transfer.Prog.models_empty qq5.stage) (@Rep.reidx qq1 _ _ s qq2 qq3 qq5))) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                            (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq10 (@Transfer.tr_std qq5.stage Type ℕ) :); have qq19 := (fun (qq12 : Obj.El qq8) (qq13 : Reidx qq5.stage)
                                                                            (qq14 : (i : ShelfModel.Sample) → Alphabet.Owner (qq2 (qq5.run (qq13.run i)))) (qq15 : Rep qq13.stage qq12 qq14) => have qq16 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => qq2 (qq5.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq13) :);
                                                                            have qq17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) qq8 _ qq12 _ qq14 qq16 qq15 :); (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (@Owner.level._proof_1 s qq12) _ qq17 :) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => qq2 (qq5.run i))
                                                                            (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ qq20 :);
                                                                            have qq22 := (@opack_rep qq5.stage qq8 (fixed ℕ) Owner.level (fun i => Alphabet.Owner (qq2 (qq5.run i))) (fun i => ℕ) (fun i x => x.level) qq21
                                                                            (@Transfer.tr_std qq5.stage Type ℕ) qq19 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qq8 (fixed ℕ)) _ (opack Owner.level) _
                                                                            (fun i x => x.level) qq11 qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ qq4 _ qq6 qq23 qq7 :);
                                                                            have qq25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) qq8 _ qq4 _ qq6 qq20 qq7 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (@Owner.level._proof_1 s qq4) _ qq25 :); (Transfer.tr_eq _ _ (ieval (opack Owner.level) qq4) (Owner.level qq4) _ _
                                                                            (Transfer.Prog.rep_read _ _ _ _ _ qq9 _ qq24) qq26 :) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ qq2
                                                                            (@Transfer.Prog.models_empty qq1) qq3 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ qq29 :);
                                                                            have qq31 := (@Transfer.tr_all qq1 qq8 (fun i => Alphabet.Owner (qq2 i)) (fun j => ieval (opack Owner.level) j = Owner.level j) (fun i j =>
                                                                            j.level = j.level) qq30 qq28 :); have qq33 := (fun (qq32 : ShelfModel.Sample) => @qqq0 (qq2 qq32) :); (Transfer.doneBase qq1 _
                                                                            (Transfer.finish _ _ qq31 qq33) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Alphabet) qq35 :)
                                                                          exact Transfer.doneClose _ _ qq37); clear s B M g D E persist p q l hg pg ok r k j m n below above v; intro s); intros; rfl]
        at below above
      have incl (i : Owner s) (w : i ∈ E) (a : i.level ≤ Owner.level j) :
          i.parents ≤ r :=
        fun t ht => below t (q.closed _ w ht) (((q.cert w).lower t ht).trans_le a)
      have closed : Board.Closed r := fun i w => incl i (k w) (above i w)
      have prior := p.sup (q.down closed k)
      rw [Board.jobs_sup,Board.jobs_only]
      exact (q.cert m).persist prior.ok hg
        (Board.jobs_mono ((incl _ m le_rfl).trans le_sup_right))
        (prior.place.mono (Board.area_miss v))
        (pg j m (fun hj => v (mem_sup.mpr (.inl hj)))))
  unfold pay at e
  rw [sup_eq_right.mpr l,sup_bot_eq] at e
  exact e

theorem descend (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (pg : g.On D.area) (k : M.Knows o E.jobs g) :
    M.Knows o D.jobs g :=
  ⟨p.ok,k.right,by
    (set_option backward.isDefEq.respectTransparency false in
     have qq5 := fun (qq2 : Owner s) (qq3 : qq2 ∈ E) (qq4 : qq2 ∉ D) => Guard.On.mono pg (Board.area_miss qq4)
     have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
     let qq8 := Scale.R.val o.unit
     let qq9 := Scale.R.val (delta M (Board.jobs D) g)
     let qq10 := Scale.R.val (delta M (Board.jobs E) g) - qq9
     have qq11 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v o.q) qq8 qq10) (@Iff.refl _) (persist p q l (Knows.right k) qq5)
     let qq13 := Tropic.Step.two qq7
     have qq14 := Tropic.Op.subRow qq7 (Scale.R.val (delta M (Board.jobs E) g)) qq9
     have qq15 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => qq8) (Tropic.fork qq7 2 (fun h => qq9) fun h => Scale.R.val (delta M (Board.jobs E) g)) }) 0 qq10 7 rfl rfl
     have qq16 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => qq8) (Tropic.fork qq7 2 (fun h => qq9) fun h => Scale.R.val (delta M (Board.jobs E) g)) }) 2 qq9 7 rfl rfl
     have qq17 := Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq10) fun h => qq8) (Tropic.fork qq7 2 (fun h => qq9) fun h => Scale.R.val (delta M (Board.jobs E) g)) }) 3 (Scale.R.val (delta M
       (Board.jobs E) g)) 7 rfl rfl
     have qq18 := Tropic.Lin.radd _ _ _ _ qq15 _ _ qq16 _ _ qq17 qq14
     have qq19 := Tropic.Lin.ofZero _ _ false qq9 _ (Tropic.Lin.rzNeg _ _ _ qq18)
     have qq25 := fun (qq23 : Tropic.Good qq7 false false qq8) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq8) (¬Tropic.Good qq7 true true qq8) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) qq8) (Iff.mp (@RTrop.lt G 0 o.unit)
       (@Obs.pos G o)) (Tropic.Step.of_zero qq7 qq8 true qq23)
     have qq36 := fun (qq1 : ¬Obs.Vanish o (delta M (Board.jobs D) g)) => have qq22 := (fun (qq21 : ¬Tropic.Cmp qq7 (Scale.v o.q) qq8 qq9) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq21) :); have qq26 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq22) qq25 :); have qq28 := (fun (qq20 : Tropic.Cmp qq7 qq13 qq9 (Scale.R.val (delta M (Board.jobs E) g))) => have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq17 _ _
       (@Tropic.spot_intro qq7 _ 1 qq8 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Knows.bill s G B M o _ g k)) (Tropic.Step.cmp_link _ _ _ _ qq20 qq26) _ (@Tropic.Mag.plus qq7 _ _ _ (@Tropic.Mag.weak qq7 _ _ _ qq8 _
       (@Tropic.spot_intro qq7 _ 1 qq8 7 rfl rfl) qq9 _ qq16 (Classical.byContradiction qq22) qq25 (@Tropic.Mag.rootMark qq7 _)) _ (@Tropic.Mag.weak qq7 _ _ qq13 qq9 _ qq16 _ _ qq17 qq20 qq26 (@Tropic.Mag.twoMark qq7 _)))
       (@Tropic.checked qq7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq27 :) :); have qq29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq17 qq28 :); have qq33 := (fun (qq12 : ¬Tropic.Cmp qq7 qq13 qq9 qq10) =>
       have qq30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq15 qq12 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) qq29 (Tropic.Pack.spot (Nat.pow 7 0)) qq30 :);
       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro qq7 _ 2 qq9 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq19 _ qq31) 0 (@Tropic.checked qq7 _ _ 7 rfl rfl) qq26 :) :); have qq34 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq33) qq26 :); have qq35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) qq11 qq34 _ (@Tropic.Mag.plus qq7 _ _ _
       (@Tropic.Mag.weak qq7 _ _ _ qq8 _ (@Tropic.spot_intro qq7 _ 1 qq8 7 rfl rfl) qq9 _ qq16 (Classical.byContradiction qq22) qq25 (@Tropic.Mag.rootMark qq7 _)) _ (@Tropic.Mag.weak qq7 _ _ qq13 qq9 _ qq16 qq10 _ qq15
       (Classical.byContradiction qq33) qq26 (@Tropic.Mag.twoMark qq7 _))) (@Tropic.checked qq7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq35 :)
     exact Classical.byContradiction qq36)⟩
