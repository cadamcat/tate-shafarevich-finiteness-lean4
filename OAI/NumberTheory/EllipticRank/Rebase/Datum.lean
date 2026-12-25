-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.FullRead

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

instance digit : DigitPage b.paper where
  cut_vy hp hx hy xy := b.cut_vy hp hy hx xy
  cut_comp hp hx hy hw xy yw := b.cut_comp hp hy hx xy hw yw
  arc_on hp hx ha := fan (leg := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => Plot.app (Plot.app (Plot.app (Plates.legal_arc (paper b) I) (legal_auto p4_2 I)) (legal_auto p4_3 I)) (legal_auto p4_4 I)) (z.arc_on hp (b.width hx) ha)
    (b.sends_arc hp hx ha)
  arc_step hp hx ha ad dc c := ((b.sends_arc hp hx ha _).sub (b.sends_arc hp hx ha _)).eq
    (b.sends_arc hp hx (ha.trans_le ad) _) (z.arc_step hp (b.width hx) ha ad dc c)
  arc_shift {p _ _} hp hx ha d k := by
    have p0 : 0 < p.num ^ k := by
      have i := p.num_pos
      (suffices q0 : ∀ {x13 : Nat.Primes}, (@LT.lt ℝ _ 0 (Nat.cast x13.val)) → ∀ (x15 : ℤ), @LT.lt ℝ _ 0 (Nat.cast x13.val ^ x15) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
          have q16 := @instPowHy._proof_1 ℝ ℤ ZPow.toPow (HPrime.num p) k
          have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q28 := (fun
            (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
            (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q1)
            (q12 : ∀ (x25 : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run x25)).val)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
            (@Transfer.tr_std q11.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
            (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ p q2 q3 q11))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
            (HPrime.num p) _ (fun i => Nat.cast (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q25 := (fun (q13 : ShelfModel.Sample → ℤ) (q14 : Rep q11.stage k q13) =>
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ k _ q13 q18 q14 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p ^ k :) _ ((fun i => Nat.cast (q2
            (q11.run i)).val ^ q13 i : (ShelfModel.Sample → ℝ)) :) q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun
            (q22 : ShelfModel.Sample) => q0 (q12 q22) (q13 q22) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℤ) q25 :) :);
            (Transfer.dischargeProof _ _ _ i _ q10 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q28 :)
          exact Transfer.doneClose _ _ q30); clear p hp k i; intro p i k); positivity
    exact (b.sends_arc hp hx (mul_pos ha p0) _).eq (b.sends_arc hp hx ha _)
      (z.arc_shift hp (b.width hx) ha d k)
  arc_free_mass {p x a d} hp hx ha ad s := by
    have f := z.arc_on hp (b.width hx) ha
    have s' := b.sends_arc hp hx ha
    apply free_projected ((fan (leg := by exact fun I => Plot.app (Plot.app (Plot.app (Plates.legal_arc (paper b) I) (legal_auto p I)) (legal_auto x I)) (legal_auto a I)) f s').proj d) (b.paper.free_Vy_dim hp x) le_top
    have r : VF.SliceOK p a d := ⟨ha,ad,s⟩
    rw [Hom.image_top,(s' d).projector_dim (b.ff (b.slim hx) hp) (f.proj d),
      (b.syncU.arc_free hp (b.slim hx) r).dim,(b.syncL.arc_free hp (b.slim hx) r).dim,
      ← mul_sub, ← sub_mul]
    rfl
  cut_arc hp hx hy xy ha d := ((b.sends_cut hp hy hx xy).comp (b.sends_arc hp hy ha d)).eq
    ((b.sends_arc hp hx ha d).comp (b.sends_cut hp hy hx xy))
    (z.cut_arc hp (b.width hx) (b.width hy) (b.near_le xy) ha d)
  arc_vy hp j ha d := ((b.sends_arc hp j.right ha d).comp (b.sends_vy hp j)).eq
    ((b.sends_vy hp j).comp (b.sends_arc hp j.left ha d))
    (z.arc_vy hp (b.pass j) ha d)
  arc_shift_vy {p _ _ e _} hp hx hy w ha d := by
    have t := b.sends_vy hp (b.paper.pass_power (p := p) (e := e) hx hy (by (set_option backward.isDefEq.respectTransparency false in
                                                                             rename_i qi1 qi2 qi3 _
                                                                             let q2 := (paper b).toSettings
                                                                             let q3 := Scale.v q2.sharp
                                                                             let q4 := qi2 + Params.fare (paper b).toParams p (hnatCast e)
                                                                             let q5 := q4 - qi3
                                                                             let q6 := max q5 0
                                                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                             let q9 := Tropic.Step.one q8
                                                                             have q10 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1
                                                                                                                   (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h =>
                                                                               q5) fun h => q9)) }) 0 (Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) 7 rfl rfl
                                                                             have q11 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1
                                                                                                                   (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h =>
                                                                               q5) fun h => q9)) }) 1 (Tropic.Step.zero q8) 7 rfl rfl
                                                                             have q12 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1
                                                                                                                   (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h =>
                                                                               q5) fun h => q9)) }) 2 q6 7 rfl rfl
                                                                             have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q8 q6 (Tropic.Step.zero q8))
                                                                             have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                             let q16 := Tropic.Step.two q8
                                                                             have q17 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 7 rfl rfl) q5 _
                                                                               (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) q6 _ q12 (@Tropic.Op.subRow q8 q6 q5)))
                                                                             let q21 := q2.bar
                                                                             have q22 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q21 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                             have q23 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q21 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                             have q27 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1
                                                                                                                   (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h =>
                                                                               q5) fun h => q9)) }) 4 q5 7 rfl rfl
                                                                             have q28 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1
                                                                                                                   (fun h => Tropic.Step.zero q8) fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h =>
                                                                               q5) fun h => q9)) }) 3 (Tropic.Op.sub q8 q6 q5) 7 rfl rfl
                                                                             have q36 := fun (q1 : ¬AlmostLE q3 q4 qi3) => have q20 := (fun (q19 : ¬Tropic.Cmp q8 q3 q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                                                               have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :); have q26 := (fun (q18 : Tropic.Cmp q8 q16 q6 q5) =>
                                                                               have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 q9 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) w)
                                                                               (Tropic.Step.cmp_link _ _ _ _ q18 q24) _ (@Tropic.Mag.plus q8 _ q3 _ (@Tropic.Mag.weak q8 _ q3 q3 q9 _ (@Tropic.spot_intro q8 _ 5 q9 7 rfl rfl) q6 _ q12
                                                                               (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q8 q3)) _ (@Tropic.Mag.weak q8 _ q3 q16 q6 _ q12 q5 _ (@Tropic.spot_intro q8 _ 4 q5 7 rfl rfl) q18 q24
                                                                               (@Tropic.Mag.twoMark q8 q3))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q31 := (fun (q15 : ¬Tropic.Cmp q8 q16 q6
                                                                               (Tropic.Op.sub q8 q6 q5)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q26)
                                                                               (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q15) :); (Tropic.Lin.finish q8
                                                                               ({ base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 (Tropic.Step.zero q8)) (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8)
                                                                                    fun h => q6)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q6 q5) (Tropic.fork q8 4 (fun h => q5) fun h => q9)) }) false q6 false (Tropic.Pack.spot
                                                                               (Nat.pow 7 2)) q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q17 _ q29) 0 (@Tropic.checked q8 _ _ 7 rfl rfl) q24 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                                                               (Classical.byContradiction q31) q24 :); have q33 := (Tropic.Op.maxComp q8 q5 (Tropic.Step.zero q8) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                               (Nat.pow 7 1)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q10 q33) :);
                                                                               (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q34) 0 (@Tropic.checked q8 _ _ 7 rfl rfl) q24 :)
                                                                             exact Classical.byContradiction q36)))
    exact ((b.sends_arc hp hy ha d).comp t).eq (t.comp (b.sends_arc hp hx ha d))
      (z.arc_shift_vy hp (b.width hx) (b.width hy) (b.near_eq w) ha d)
  cut_shift_zero hp hx hy w hd i := ((b.sends_cut hp hy hd (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 qi3 qi4 qi5 qi6
                                                                let q2 := (paper b).toSettings
                                                                let q3 := Scale.v q2.sharp
                                                                let q4 := max (qi6 - qi4) 0
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := Tropic.Step.zero q6
                                                                let q8 := Tropic.Op.sub q6 q4 q7
                                                                let q9 := Params.fare (paper b).toParams qi2 (hnatCast qi5)
                                                                let q10 := Tropic.Step.one q6
                                                                let q11 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2
                                                                                                   (fun h => q4) fun h => max (qi3 + q9 - qi4) 0)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q10) fun h => qi6 - qi4) (Tropic.fork q6 6
                                                                                                   (fun h => qi4) fun h => qi6))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q4 (qi6 - qi4)) fun h =>
                                                                  qi3) (Tropic.fork q6 10 (fun h => hintCast (hnatCast qi5) * HPrime.log qi2 / hnatCast q2.n) fun h => qi3 + q9)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h =>
                                                                  qi3 + q9 - qi4) fun h => Tropic.Op.sub q6 (max (qi3 + q9 - qi4) 0) (qi3 + q9 - qi4)) (Tropic.fork q6 14 (fun h => qi6 - q9) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 (max
                                                                  (qi6 - q9) 0) (qi6 - q9)) fun h => max (qi6 - q9) 0)))) }
                                                                have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 33 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 33 rfl rfl)
                                                                  (Tropic.Op.subRow q6 q4 q7)
                                                                have q13 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                have q14 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q11 1 q7 33 rfl rfl) rfl
                                                                let q16 := Tropic.Step.two q6
                                                                have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 5 _ 33 rfl rfl) qi4 _
                                                                  (@Tropic.spot_intro q6 q11 6 qi4 33 rfl rfl) qi6 _ (@Tropic.spot_intro q6 q11 7 qi6 33 rfl rfl) (@Tropic.Op.subRow q6 qi6 qi4))) _ (@Tropic.Lin.radd q6 q11 _ _
                                                                  (@Tropic.spot_intro q6 q11 8 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 33 rfl rfl) q4 _ (Tropic.spot_intro q6 q11 2 q4 33 rfl rfl) (@Tropic.Op.subRow q6 q4 _))
                                                                have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 qi3 _ (@Tropic.spot_intro q6 q11 9 qi3 33 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 q11 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 11 _ 33 rfl rfl) rfl))
                                                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 12 _ 33 rfl rfl) qi4 _ (@Tropic.spot_intro q6 q11 6 qi4 33 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 q11 11 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ qi4)) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _
                                                                  (@Tropic.spot_intro q6 q11 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 3 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                                have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 33 rfl rfl) qi6 _
                                                                  (@Tropic.spot_intro q6 q11 7 qi6 33 rfl rfl) (@Tropic.Op.subRow q6 qi6 _)) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _
                                                                  (@Tropic.spot_intro q6 q11 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 16 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                                have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                                have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                                have q24 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q11 1 q7 33 rfl rfl) q23
                                                                have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q22) (Tropic.Pack.spot (Nat.pow 33 1)) q24
                                                                let q29 := q2.bar
                                                                have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                                have q37 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q11 9 qi3 33 rfl rfl) (@And.left _ _ hx)
                                                                have q45 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 13 _ 33 rfl rfl) (@Tropic.Op.maxX q6 _ q7)
                                                                have q48 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 15 _ 33 rfl rfl) (@Tropic.Op.maxX q6 _ q7)
                                                                have q64 := fun (q1 : ¬AlmostLE q3 qi6 qi4) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 q3 q10 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                                                                  have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 4 q10 33 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q11 2 q4 33 rfl rfl) (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q6 q3) :); have q60 := (fun (q15 : Tropic.Cmp q6 q16 q4 q8) =>
                                                                  have q34 := (fun (q26 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 (qi6 - qi4))) => Tropic.Step.cmp_link _ _ _ _ q15 q32 (Tropic.Op.maxComp q6 (qi6 - qi4) q7 q26) :);
                                                                  have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q11 8 _ 33 rfl rfl) q35 :);
                                                                  have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q36 (Tropic.Pack.spot (Nat.pow 33 9)) q37 :); have q43 := (fun
                                                                  (q39 : Tropic.Promo q6 true q8 (max (qi3 + q9 - qi4) 0)) => have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q6 q11 q3 _ (@Tropic.Mag.weak q6 q11 q3 q16 q4 _
                                                                  (Tropic.spot_intro q6 q11 2 q4 33 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) q15 q32 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q11 q3 q16 q8 _
                                                                  (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 3 _ 33 rfl rfl) (@Tropic.Step.promo_cmp q6 q8 _ _ q39) (@Tropic.Step.cmp_link q6 q16 q4 q8 q15 q32)
                                                                  (@Tropic.Mag.twoMark q6 q3))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 3 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q10 33 rfl rfl)
                                                                  (@Iff.mp _ _ (@Iff.refl _) w) (@Tropic.Step.cmp_link q6 q16 q8 _ (@Tropic.Step.promo_cmp q6 q8 _ _ q39) (@Tropic.Step.cmp_link q6 q16 q4 q8 q15 q32)) _ q41
                                                                  (@Tropic.checked q6 q11 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 3 _ 33 rfl rfl) q43 :);
                                                                  have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q44 (Tropic.Pack.spot (Nat.pow 33 13)) q45 :); have q53 := (fun
                                                                  (q51 : Tropic.Good q6 true true q8) => have q52 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q6 (qi6 - qi4) q7) q51 :); (Tropic.Step.cmp_link _ _ _ _ q15 q32 q52 :) :);
                                                                  have q55 := (fun (q17 : ¬Tropic.Promo q6 true q8 (max (qi6 - q9) 0)) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 16 _ 33 rfl rfl) q17 :);
                                                                  have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q47 (Tropic.Pack.spot (Nat.pow 33 15)) q48 :);
                                                                  have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q25 _ q38) _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) :); (Tropic.Lin.finish q6 q11 true q8 true
                                                                  (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
                                                                  (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 33 16)))))))) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.spot (Nat.pow 33 9))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.spot (Nat.pow 33 15))))) q50 0 (@Tropic.checked q6 q11 _ 33 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                                                  (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q16 _ _ q56 (Tropic.Step.cmp_link _ _ _ _ q15 q32) :); have q58 := (Tropic.Mag.plus _ _ _ _ q40 _
                                                                  (@Tropic.Mag.plus q6 q11 q3 _ (@Tropic.Mag.weak q6 q11 q3 q16 q4 _ (Tropic.spot_intro q6 q11 2 q4 33 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) q15 q32
                                                                  (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q11 q3 q16 q8 _ (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 16 _ 33 rfl rfl) q56
                                                                  (Tropic.Step.cmp_link _ _ _ _ q15 q32) (@Tropic.Mag.twoMark q6 q3))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 16 _ 33 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q11 4 q10 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) i) q57 _ q58 (@Tropic.checked q6 q11 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                                                                  have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q8 33 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                  (Nat.pow 33 1)) q14 (Tropic.Pack.spot (Nat.pow 33 0)) q61 :);
                                                                  (Tropic.Lin.finish q6 q11 false q4 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q62) 0 (@Tropic.checked q6 q11 _ 33 rfl rfl) q32 :)
                                                                exact Classical.byContradiction q64))).comp
    (b.sends_vy hp (b.paper.pass_power hx hy w))).zero_of
      (z.cut_shift_zero hp (b.width hx) (b.width hy) (b.near_le w) (b.width hd) (b.near_le i))
  ey_arc_surj {s _ _} hs hp hx w := ((b.sends_ey hs hp hx).comp (b.sends_arc hp hx s.a_pos _)).surj
    (b.ff (b.slim hx) hp) (b.fy hs hp _) (by rw [Hom.image_comp,b.syncU.ey_arc hs hp w])
  ey_prefix_eq hs hp hx ha g e h := b.full_read hp hx ha g hs h e
  prefix_le_ey hs hp hx ha g h := b.suffix_rolls hp hx ha g hs h

end Span

end OAI.NumberTheory.RankCircuits.Square
