-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: base moved to Foundation; new station holder. -/
module

public import OAI.NumberTheory.RankCircuits.Archive.Foundation
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

set_option synthInstance.maxSize 4096

namespace Square

structure Shell (q : Params) where
  motor : Motor q
  liner : Liner true ⟨q,motor⟩
  printing : Printing (plain:=true) ⟨⟨q,motor⟩,liner⟩

abbrev Shell.plates {q} (s : Shell q) : Plates true :=
  ⟨⟨⟨q,s.motor⟩,s.liner⟩,s.printing⟩

structure Moor (t : Plates true) where
  pages : Pages t
  unit_eq : t.unit = 1
  discount : t.rate.val ≺ₐ[t.h.v] 1
  price_page : PricePage t
  anchor : Anchorage ⟨⟨t,pages⟩,unit_eq,discount,price_page⟩
  grid : GridAction t.toSheets

structure Dock (q : Params) where
  shell : Shell q
  moor : Moor shell.plates

abbrev Dock.station {q} (s : Dock q) : Station :=
  ⟨⟨⟨s.shell.plates,s.moor.pages⟩,s.moor.unit_eq,s.moor.discount,s.moor.price_page⟩,s.moor.anchor,s.moor.grid⟩

theorem Dock.ofStation {q : Params} (z : Station) (e : z.toParams = q) :
    ∃ s : Dock q, s.station = z := by
  subst q
  exact ⟨⟨⟨z.motor,z.liner,z.printing⟩,⟨z.pages,z.unit_eq,z.discount,z.price_page,z.anchor,z.grid⟩⟩, rfl⟩

end Square

/-- Archive for activation and torque, with station on prescribed parameters.
Additional availability for particular steps is kept separately. -/
structure Archive extends Filing where
  dock : Dock toFiling.params

namespace Archive

abbrev main (z : Archive) := z.dock.station

instance (z : Archive) : Pages z.main.toPlates := z.main.pages
instance (z : Archive) : PricePage z.main.toPlates := z.main.price_page
instance (z : Archive) : z.main.C.Compact := z.main.compact

instance : Camp.main.G.Pocket := by
  constructor
  have h : logHorizonCore ≤ hlog horizonH := by
    have l := horizonH_bounds
    (suffices q0 : ∀ (capture capture_1 : ℝ), Real.exp capture ≤ capture_1 ∧ capture_1 ≤ Real.exp capture + 1 → capture ≤ Real.log capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q13 := @instAddHy._proof_1 ℝ Real.instAdd (hexp logHorizonCore) 1
        have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ logHorizonCore _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp logHorizonCore) _ (fun i => Real.exp
          (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q13 _ (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ _ q9 (@Transfer.tr_std q1 ℝ _)) :); have q29 := (fun (q5 : ShelfModel.Sample → ℝ)
          (q6 : Rep q1 horizonH q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ horizonH _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ horizonH _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp logHorizonCore + 1) _ (fun i => Real.exp (q2 i) + 1) q12 q14 :);
          have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q27 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), Real.exp (q2 (q17.run i)) ≤ q5 (q17.run i) ∧ q5 (q17.run i) ≤ Real.exp (q2
          (q17.run i)) + 1) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ logHorizonCore _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ horizonH _ (fun i => q5 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q6 q17) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 horizonH) _ q20 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog horizonH) _ (fun i => Real.log (q5 (q17.run i))) q19 q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q25 := (fun
          (q24 : ShelfModel.Sample) => q0 _ _ (q18 q24) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeProof _ _ _ l _ (Transfer.tr_and _ _ _ _ q11 q16) q27 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
        exact Transfer.doneClose _ _ q33); clear l; intro capture capture l)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l.1)).mpr l.1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (Camp.G Camp.main)
   have q3 := of_decide_eq_true (@id (decide (0 < 600000000) = true) rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 600000000
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 logHorizonCore q7) (@Iff.refl _) (Slack_horizon_gap q3)
   have q11 := fun (q9 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q9)
   have q12 := Tropic.Step.cmp_link q5 q2 q6 q7 (@And.right _ _ (@SlackS_cmp _)) q11
   let q16 := Tropic.Step.cost q5 q2
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q16) fun h => q7) (Tropic.fork q5 2 (fun h => q2) fun h => logHorizonCore)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
     hlog horizonH) fun h => Tropic.Op.sub q5 logHorizonCore (hlog horizonH)) (Tropic.fork q5 6 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2)) }
   have q19 := Tropic.spot_intro q5 q18 4 (hlog horizonH) 11 rfl rfl
   have q20 := Tropic.spot_intro q5 q18 5 (Tropic.Op.sub q5 logHorizonCore (hlog horizonH)) 11 rfl rfl
   have q21 := Tropic.Op.leSub q5 logHorizonCore (hlog horizonH)
   have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 logHorizonCore (hlog horizonH))) q21 h
   have q23 := Tropic.Lin.ofGood _ _ _ logHorizonCore _ _ _ q20 q22
   have q27 := fun (q15 : ¬Tropic.Promo q5 true logHorizonCore (hlog horizonH)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q15) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q24 :); (Tropic.Lin.finish q5 q18 true logHorizonCore true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q25 0
                                                                                        (@Tropic.checked q5 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ _) logHorizonCore_pos) :)
   have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
   let q29 := Tropic.Step.two q5
   have q30 := Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q8)
   have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl)
   have q32 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q31)
   have q34 := Tropic.spot_intro q5 q18 3 logHorizonCore 11 rfl rfl
   have q37 := fun (q35 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
   have q41 := Tropic.Mag.weak _ _ _ q29 _ _ q34 _ _ q19 q28 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q6)
   have q46 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 6 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 7 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 2 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q48 := Tropic.spot_intro q5 q18 7 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
   have q49 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (SlackS 600000000))
   have q52 := fun (q45 : ¬Tropic.Promo q5 true q7 q2) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q2 11 rfl rfl) q45 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q48 q49) :);
     (Tropic.Lin.finish q5 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 1 (@Tropic.checked q5 q18 _ 11 rfl rfl)
        (Tropic.Step.pos_one q5) :)
   have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q29 _ _ q53 q12) (Tropic.Mag.rootMark q5 q6)
   have q59 := fun (q1 : ¬Much q2 1 (hlog horizonH)) => have q14 := (fun (q13 : ¬Tropic.Cmp q5 q2 (hlog horizonH) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q43 := (fun (q33 : Tropic.Cmp q5 q29 q16 q7) =>
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) q33 q37 (Tropic.Mag.twoMark q5 q6) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q38) (@Tropic.checked q5 q18 _ 11 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl)
     (Classical.byContradiction q14) q30 q39 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) _ _ q34 q8 q12 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q43) q37 (Tropic.Mag.twoMark q5 q6) :);
     have q55 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q44 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ q55 (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
     have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (Classical.byContradiction q14) q30 q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q8 q12 _ (Tropic.Mag.plus _ _ _ _ q57 _ q41) (@Tropic.checked q5 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
   exact Classical.byContradiction q59)

instance (z : Archive) (g : Scale) [Fact (g < Camp.main.G)] :
    Arena.BoxCompact (z.main.C.views g) := z.main.box g

example (z : Archive) : Pages z.main.toPlates := inferInstance
example (z : Archive) : z.main.C.Compact := inferInstance
example (z : Archive) : z.main.G.Pocket := inferInstance

end Archive
end OAI.NumberTheory.RankCircuits
