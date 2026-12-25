-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/-!
# Two bounds using translation bandwidth

The relative rank of the discarded rows is at most 21/L², and
on the entire band the offset varies (one-sided) by at most 1/L.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Growth Pas Op EC Param

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}

lemma band_le (u : Param) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) :
    (band n s : ℝˢ) ≤ std (21 / u.L ^ 2) * (u.k n s : ℝˢ) := by
  have hm : 1 ≤ (n : ℝˢ) * std s := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := hnatCast n * std s
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        have q7 := fun (q3 : Tropic.Good q5 false false (std s)) => @Iff.mp (0 < std s) (¬Tropic.Good q5 true true (std s)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std s)) (@std_strictMono _ _ _ _ hs)
                                          (Tropic.Step.of_zero q5 (std s) true q3)
                                        let q8 := Tropic.Step.two q5
                                        let q9 := Tropic.Step.one q5
                                        have q10 := Tropic.Step.cmp_link q5 q8 (std s) q9 (@And.left _ _ (@trop_std s)) q7
                                        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q12 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
                                        have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast n) q9) q12 hn
                                        have q14 := Tropic.Step.prod_nz q5 (hnatCast n) (std s) q2 rfl (Tropic.Step.cmp_z _ _ _ _ q13) q7
                                        have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) 1 (hnatCast n) 11 rfl rfl
                                        have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) 2 (std s) 11 rfl rfl
                                        have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) 3 q2 11 rfl rfl
                                        have q18 := Tropic.Mag.ofMul _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Hy ℝ) q2) q14
                                        have q19 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q18)
                                        have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q8 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl))) _ q19
                                        have q21 := Tropic.Op.orElim _ _ (@And.right _ _ (@trop_std s)) q7
                                        have q22 := Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl) _ _ q16 q21 q10 (Tropic.Mag.rootMark q5 q8)
                                        have q24 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ q17 q9 _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl)
                                          (@Tropic.Op.subRow q5 q9 q2)))
                                        have q28 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) 4 (Tropic.Op.sub q5 q9 q2) 11 rfl rfl
                                        have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) 0 q9 11 rfl rfl
                                        have q35 := fun (q33 : ¬Tropic.Good q5 true false (std s)) => @Iff.mp (0 < std s) (¬Tropic.Good q5 true true (std s)) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (std s)) (@std_strictMono _ _ _ _ hs)
                                          (Tropic.Step.sign_cover _ _ q33)
                                        have q36 := Tropic.Step.prod_sign q5 (hnatCast n) (std s) q2 rfl false false (trop_hnatCast n) (Classical.byContradiction q35)
                                        have q38 := fun (q32 : Tropic.Good q5 true true q2) => Tropic.Step.prod_nz q5 (hnatCast n) (std s) q2 rfl (Tropic.Step.cmp_z _ _ _ _ q13) q7 (Tropic.Step.sign_zero _ _ q36 q32)
                                        have q43 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                        have q45 := fun (q1 : ¬1 ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q9 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q9 q2) (@Tropic.Step.sign_cover q5 _ q25)) :);
                                          have q29 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 (Classical.byContradiction q27) :); have q40 := (fun (q23 : ¬Tropic.Cmp q5 q8 q2 q9) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q23) (Tropic.Pack.spot (Nat.pow 11 4)) q29 :); (Tropic.Lin.finish q5
                                          ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => hnatCast n) (Tropic.fork q5 2 (fun h => std s) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                          Tropic.Op.sub q5 q9 q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                          (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                          (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl)
                                          (Classical.byContradiction q40) q14 (Tropic.Mag.rootMark q5 q8) :); have q42 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q22 _ q41) :);
                                          have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q15 q13 q10 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                                        exact Classical.byContradiction q45)
  have h := (u.k_sized hn hs).lower
  (suffices q0 : ∀ {n : ℕ}, Nat.cast n * (s * L u ^ OfNat.ofNat (nat_lit 2)) ≤ Nat.cast (upDy (Nat.cast n * (s * L u ^ OfNat.ofNat (nat_lit 2)))) → OfNat.ofNat (nat_lit 1) ≤ Nat.cast n * s → Nat.cast ⌈Nat.cast
     (nat_lit 20) * s * Nat.cast n⌉₊ ≤ OfNat.ofNat (nat_lit 21) / L u ^ OfNat.ofNat (nat_lit 2) * Nat.cast (upDy (Nat.cast n * (s * L u ^ OfNat.ofNat (nat_lit 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Hy ℝ) := hnatCast n
      let q5 := s * L u ^ 2
      let q6 := std q5
      let q9 := fixed ℝ
      let q17 : (Hy ℝ) := hnatCast (k u n s)
      let q32 := 20 * std s
      have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
      have q43 := @instMulHy._proof_1 ℝ Real.instMul (std (21 / L u ^ 2) :) q17
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q4 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q6 _ (fun i => q5) q10 (@Transfer.tr_std q1 ℝ q5) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q4 q6) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q4 * q6) _ (fun i => Nat.cast (q2 i) * q5) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n q5) _ q7 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k u n s) _ (fun i => upDy (Nat.cast (q2 i) * q5)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (k u n s)) _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q17 _ (fun i => Nat.cast (upDy (Nat.cast (q2 i) * q5))) q13 q16 :); have q19 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q54 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q20.run i)) * q5 ≤ Nat.cast (upDy (Nat.cast (q2 (q20.run i)) * q5))) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage ℝ 1) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q20.run i))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q3 q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q4 _
        (fun i => Nat.cast (q2 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std s) _ (fun i => s) q25 (@Transfer.tr_std q20.stage ℝ s) :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q4 (std s)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q4 * std s) _ (fun i => Nat.cast (q2 (q20.run i)) * s) q22 q27 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q53 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), 1 ≤ Nat.cast (q2 (q20.run (q30.run i))) * s) =>
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ _ _ _
        (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ s)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q32 _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q4 _ (fun i => Nat.cast (q2 (q20.run (q30.run i)))) q34 (@Transfer.Prog.rep_read _ _ _ _ _ q9
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q20) q30))) :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q32 q4) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q32 * q4) _ (fun i => Nat.cast 20 * s * Nat.cast (q2 (q20.run
        (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 (q32 * q4)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (band n s) _
        (fun i => ⌈Nat.cast 20 * s * Nat.cast (q2 (q20.run (q30.run i)))⌉₊) (@Transfer.Prog.models_empty q30.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (band n s)) _ q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (band n s)) _ (fun i => Nat.cast ⌈Nat.cast 20 * s * Nat.cast (q2 (q20.run (q30.run i)))⌉₊) (@Transfer.Prog.models_empty q30.stage) q40 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k u n s) _ (fun i => upDy (Nat.cast (q2 (q20.run (q30.run i))) * q5)) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (dyLen._proof_1 n q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q20) q30))) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (k u n s)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std (21 / L u ^ 2) :) _ (fun i => 21 / L u ^ 2 :) (@Transfer.Prog.models_empty q30.stage)
        (@Transfer.tr_std q30.stage ℝ (21 / L u ^ 2 :)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q17 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q20.run (q30.run i))) * q5))) q46 q45 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (std (21 / L u ^ 2) * q17 :) _ (fun i => 21 / L u ^ 2 * Nat.cast (upDy (Nat.cast (q2 (q20.run (q30.run i))) * q5)) :) q41 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q47) :);
        have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 (q21 (q30.run q50)) (q31 q50) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q49 q51) :) :);
        (Transfer.dischargeProof _ _ _ hm _ q29 q53 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :)
      exact Transfer.doneClose _ _ q57); clear n hn hm h; intro n h hm)
  have hl := u.L_pos
  calc
    _ ≤ 20 * s * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 21 * s * n := by linarith
    _ = (21 / u.L ^ 2) * ((n:ℝ) * (s*u.L^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

section

variable {S : Obj.{0}} [HIdx S] {k : ℕˢ}
    (p : HP S (HFin k)) (h : ℕˢ)
    {K G : Type} [Field K] [Group G]

def highRows : IPred S := icomp ((Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Prop) (fun ρ x => x.val < (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) h) (IPred (HFin k)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 h q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
                                        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q2 q6 q3 :);
                                        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q4 i))
                                        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :);
                                        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2)
                                        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) h) (IPred (HFin k)) (fun i =>
                                        ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                      exact Transfer.doneClose _ _ q17))) : IPred (HFin k)) (hpGet p)

lemma high_low :
    mask (highRows p h) + mask (lowRows p h) = (1 : Op S K G) := by
  unfold highRows
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : DecidableEq x10), ∀ {x12 : ℕ}, ∀ (x13 : ℕ), ∀ (x14 : Port x10 (Fin x12)), @Eq (Matrix x10 x10 (MonoidAlgebra K G)) (@HAdd.hAdd (Matrix x10 x10 (MonoidAlgebra K G)) (Matrix x10 x10
     (MonoidAlgebra K G)) (Matrix x10 x10 (MonoidAlgebra K G)) (@instHAdd (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.add x10 x10 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma
     (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommMonoid))))) (@Matrix.diagonal x10 (MonoidAlgebra K G) _ _ (fun (i : x10) => @ite (MonoidAlgebra K G) (((fun x =>
     x.val < x13) ∘ x14.get) i) (Classical.propDecidable (((fun x => x.val < x13) ∘ x14.get) i)) 1 0)) (@Matrix.diagonal x10 (MonoidAlgebra K G) _ _ (fun (i : x10) => @ite (MonoidAlgebra K G) ((fun x => x13 ≤ (x14.get x).val) i)
     (Classical.propDecidable ((fun x => x13 ≤ (x14.get x).val) i)) 1 0))) (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.one x10 (MonoidAlgebra K G) _
     (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G)
     (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) h
      have q36 := fun (q20 : ShelfModel.Stage) => have q34 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 h q21) => have q32 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 k q23) => have q25 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q23 i)) (@Transfer.Prog.models_empty q20) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q20 Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (@Transfer.Prog.fits q20
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2) q19 (IPred (HFin k)) (fun i => ⟨⟨PUnit.unit, q23 i⟩, q21 i⟩) q26 q30 :); (Transfer.doneBase q20 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q34 :)
      have q37 := Transfer.doneClose _ _ q36
      let q38 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2) q19 (IPred (HFin k)) q37
      let q39 := icomp q38 (hpGet p)
      let q40 : (Op S K G) := mask q39
      have q41 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd q40 (mask (lowRows p h))
      have q42 := @icomp._proof_1 S (HFin k) (fixed Prop) q38 (hpGet p)
      have q64 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi1 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q76 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q74 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage k q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q7
        (@Transfer.Prog.models_empty q4.stage) q8 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin
        (q7 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q14 :); have q72 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage h q9) => have q70 := (fun (q16 : Reidx q4.stage)
        (q17 : (i : ShelfModel.Sample) → Port (q2 (q4.run (q16.run i))) (Fin (q7 (q16.run i)))) (q18 : Rep q16.stage p q17) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run
        (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q4) q16) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
        (Rep.reidx q8 q16) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q7
        (q16.run i))) q43 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q46 (@Transfer.tr_std q16.stage Type Prop) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) _ q38 _ (fun i x => x.val < q9 (q16.run i)) q47 (@Transfer.Prog.rep_read _ _ _ _ q19 _ q37 _ (@Transfer.Prog.models_push _ _ _ _ _ h _ _ q44 (@Rep.reidx _ _ _ h q9 q10 q16))) :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S (HFin k) p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q17 q46 q18) :); have q50 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S (HFin k)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k)
        (fixed Prop)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (HFin k)) (fixed Prop)) q38) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q16.run i))⟩, Fin (q7 (q16.run i))⟩, Prop⟩, fun x =>
        x.val < q9 (q16.run i)⟩) (fun i => (q17 i).get) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q16.run i)) q43 (Rep.reidx q6 q16) :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q50 :); have q53 := (@Transfer.Prog.models_push ((q16.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (((fun ρ =>
        ρ.1.2 → Prop) : ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2 → Type)) :) (((IPred S) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) : (Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2))) :) ((q39 : (Obj.El (Arr S (fixed Prop)))) :) (((fun i => ⟨⟨PUnit.unit, q2 (q4.run (q16.run i))⟩, q5
        (q16.run i)⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2)) :) (((fun i => (fun x => x.val < q9 (q16.run i)) ∘ (q17 i).get) : ((i : ShelfModel.Sample) → q2 (q4.run (q16.run i)) → Prop)) :) q51 q52 :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi2 qi3 qi1 q39) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q16.run i))) q43
        (Rep.reidx (Rep.reidx q3 q4) q16) :); have q56 := (@Transfer.Prog.models_push ((q16.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Type) (((fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) : ((_ : (_ : PUnit.{1}) × Type) × Type → Type)) :) (((HMatrix S S (MonoidAlgebra K G)) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Type))) :) ((q40 : (Op S K G)) :) (((fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q16.run i))⟩, q2 (q4.run (q16.run i))⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (((fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run (q16.run i))) (MonoidAlgebra K G) _ _ (fun (x50 : q2 (q4.run
        (q16.run i))) => @ite (MonoidAlgebra K G) (((fun x => x.val < q9 (q16.run i)) ∘ (q17 i).get) x50) (Classical.propDecidable (((fun x => x.val < q9 (q16.run i)) ∘ (q17 i).get) x50)) 1 0)) : ((i : ShelfModel.Sample) → Matrix (q2
        (q4.run (q16.run i))) (q2 (q4.run (q16.run i))) (MonoidAlgebra K G))) :) q55 q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q16.run i)) q43 (Rep.reidx q10 q16) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q16.run i)) q57 (Rep.reidx q8 q16) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 (Fin ρ.2)) (HP S
        (HFin k)) _ p _ q17 q58 q18 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@lowRows._proof_1 S k p h) _ q59 :); have q61 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) (lowRows p h)
        (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q16.run i))⟩, q5 (q16.run i)⟩) (fun i x => q9 (q16.run i) ≤ ((q17 i).get x).val) q51 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi2 qi3 qi1
        (lowRows p h)) _ q61 :); have q63 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix S S
        (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) S) q40) (mask (lowRows p h)) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (⟨⟨PUnit.unit, q2 (q4.run (q16.run i))⟩, q2 (q4.run (q16.run i))⟩) (@Matrix.diagonal (q2 (q4.run (q16.run i))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q4.run (q16.run i))) => @ite
        (MonoidAlgebra K G) (((fun x => x.val < q9 (q16.run i)) ∘ (q17 i).get) x58) (Classical.propDecidable (((fun x => x.val < q9 (q16.run i)) ∘ (q17 i).get) x58)) 1 0))) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q4.run
        (q16.run i))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q4.run (q16.run i))) => @ite (MonoidAlgebra K G) (q9 (q16.run i) ≤ ((q17 i).get x58).val) (Classical.propDecidable (q9 (q16.run i) ≤ ((q17 i).get x58).val)) 1 0)) q56 q62 :);
        have q65 := (Transfer.tr_eq (opObj S K G) _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q63) (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q51) :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q4.run (q16.run q66))) (q5
        (q16.run q66)) (q7 (q16.run q66)) (q9 (q16.run q66)) (q17 q66) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ (HP S (HFin k)) _ _ q15 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℕ) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q74 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); rename_i qi1 _ _; clear S qi1 k p h high_low; intro S capture k h p)
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split_ifs <;> first | omega | simp

private lemma high_rank [Nonempty S] {r : ℝ} (hr : 0 ≤ r)
    (hk : (h:ℝˢ) ≤ std r * k) :
    (mask (highRows p h) : Op S K G).rank ≤ r := by
  rw [highRows, ← inflate_mask, rank_inflate]
  refine ((rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  rw [rawRank_mask, hcard_hFin]
  (suffices q0 : ∀ (x14 : ℕ), ∀ {x15 : ℕ}, (Nat.cast x14 ≤ r * Nat.cast x15) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (Nat.cast
     (Nat.card { i : Fin x15 // (fun (x : Fin x15) => x.val < x14) i }) / Nat.cast x15) r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed ℝ
      have q10 := @instMulHy._proof_1 ℝ Real.instMul (std r) (hnatCast k)
      let q19 := IPred (HFin k)
      let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) h
      have q37 := fun (q21 : ShelfModel.Stage) => have q35 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 h q22) => have q33 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q21 k q24) => have q26 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ q24 (@Transfer.Prog.models_empty q21) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q22 q26 q23 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q24 i)) (@Transfer.Prog.models_empty q21) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q21 Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q21
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2) q20 q19 (fun i => ⟨⟨PUnit.unit, q24 i⟩, q22 i⟩) q27 q31 :); (Transfer.doneBase q21 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q35 :)
      have q38 := Transfer.doneClose _ _ q37
      let q39 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2) q20 q19 q38
      let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) q39
      have q56 := fun (q41 : ShelfModel.Stage) => have q54 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q41 (HFin k) q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ q42
        (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q44 (@Transfer.tr_std q41 Type Prop) :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q53 := (fun (q47 : Reidx q41) (q48 : (i : ShelfModel.Sample) → q42 (q47.run i) → Prop) (q49 : Rep q47.stage q39 q48) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => q42 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q43 q47) :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) q19 _ q39 _ q48 q50 q49 :); have q52 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q51 (@Transfer.tr_std q47.stage Type ℕ) :); (Transfer.doneBase q47.stage _ q52 :) :);
        (Transfer.discharge _ _ q19 _ _ q46 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 1) Type) q54 :)
      have q57 := Transfer.doneClose _ _ q56
      let q58 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q40 (fixed ℕ) q57
      let q59 : (Hy ℝ) := hnatCast q58
      have q60 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q59 (hnatCast k)
      have q80 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (std r) _ (fun i => r) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ r) :); have q78 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 h q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast h) _ q6 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast h) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q76 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast k) _ (fun i => Nat.cast (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (std r * hnatCast k) _ (fun i => r * Nat.cast (q4 i)) q9
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q14) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q75 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), Nat.cast (q2
        (q17.run i)) ≤ r * Nat.cast (q4 (q17.run i))) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q5 q17) :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q4 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q19 _ q39 _ (fun i x => x.val < q2 (q17.run i)) q63 (@Transfer.Prog.rep_read _ _ _ _ q20 q19 q38 _
        (@Transfer.Prog.models_push _ _ _ _ _ h _ _ q61 (@Rep.reidx q1 _ _ h q2 q3 q17))) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q58 _ (fun (i : ShelfModel.Sample) =>
        Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q64) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q58) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q59 _ (fun (i : ShelfModel.Sample) => Nat.cast (Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }))
        (@Transfer.Prog.models_empty q17.stage) q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast k) _ (fun i =>
        Nat.cast (q4 (q17.run i))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (q59 / hnatCast k) _ (fun (i : ShelfModel.Sample) => Nat.cast
        (Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }) / Nat.cast (q4 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q69) :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q8 _ (std r) _ (fun i => r) q70 (@Transfer.tr_std q17.stage ℝ r) :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q71 :); have q74 := (Transfer.finish _ _ q72 (fun (q73 : ShelfModel.Sample) =>
        q0 _ (q18 q73)) :); (Transfer.doneBase q17.stage _ q74 :) :); (Transfer.dischargeProof _ _ _ hk _ q16 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
      exact Transfer.doneClose _ _ q80); clear k p h high_rank hk; intro h k hk)
  refine div_le_of_le_mul₀ (by positivity) hr (le_trans ?_ hk)
  exact_mod_cast show (Nat.card {x : Fin k // x.val < h}) ≤ h by
    simpa using Nat.card_le_card_of_injective
      (fun x : {x : Fin k // x.val < h} => (⟨x.val.val, x.property⟩ : Fin h))
      (fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val h) e)))

end

variable (W : Workshop D s)

lemma Workshop.high_rank :
    (mask (highRows W.probe (band D.n s)) : D.script.R).rank ≤ 21 / u.L ^ 2 :=
  Jets.high_rank _ _ (by positivity) (band_le u (Fits.large D.S) W.pos)

variable {N : ℕ} [NeZero N]

private lemma bucket_bound {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < r0 := by norm_num [r0,C0]
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

lemma Workshop.band_tilt (fine : u.P ^ (100*A) ≤ N) {x y : D.S}
    (h : hval (W.probe x) ≤ hval (W.probe y) + band D.n s) :
    let b := W.label N
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => tilt N ((delta% (delta% (delta% ρ.1).1).2)
       (delta% (delta% ρ.1).2)) ≤ tilt N ((delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) + 1 / L u) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% (delta% ρ.1).1).2)) D.S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) (fun ρ => (delta% (delta% ρ.1).2)) D.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Fin N)
      (Arr D.S (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.toSpectator.1)) (label W N)) y) x)) := by
  have bh := band_le u (Fits.large D.S (n := D.n)) W.pos
  have c : r0 * (21 / u.L ^ 2) + r0 / N ≤ 1 / u.L := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
                                                         let q3 := r0 * (21 / L u ^ 2) + r0 / Nat.cast N
                                                         let q4 : ℝ := Nat.cast u.t
                                                         let q5 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q4
                                                         let q6 : ℝ := Nat.cast (r u)
                                                         let q7 := Real.log q6
                                                         have q8 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                         have q18 := fun (q9 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q10 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q9 :); have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 30715692 _))) q10 :); have q17 := (fun (q11 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                           have q15 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q14 q11 :); have q16 := (HeckeWeil.Money.stepTT _ _ _ q12 (HeckeWeil.Money.stepTT _ _ _ q13 q15) :);
                                                           (HeckeWeil.Money.crash _ q16 :) :); (HeckeWeil.Money.refuteLt _ _ q17 :)
                                                         have q19 := HeckeWeil.Money.protectCut _ q18 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have q20 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                           (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 2) HeckeWeil.Money.DB.onePos q19
                                                         have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                         have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q22
                                                         have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                         have q25 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q24
                                                         have q26 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q25) (HeckeWeil.Money.NormLemma.rr q4)
                                                         have q27 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q26 (t_big u))
                                                         let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q4)
                                                         have q32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q29) _ (HeckeWeil.Money.payLeaf 0 1 q5)
                                                         have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q32
                                                         have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ (HeckeWeil.Money.payLeaf 1 1 q29)
                                                         have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q34
                                                         have q40 := fun (q28 : q29 = q5) (q30 : q29 ≤ q7) => have q36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q35 (HeckeWeil.Money.flipEq _ _ q28) :); have q39 := (fun (q31 : q7 < q5) =>
                                                           have q37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q29 q7 q35 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q30)
                                                           (@HeckeWeil.Money.payLt 0 _ _ _ q7 q5 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q33 q31) :); (HeckeWeil.Money.crash _
                                                           (HeckeWeil.Money.stepLT _ _ _ q36 q37) :) :); (HeckeWeil.Money.refuteLt _ _ q39 :)
                                                         have q41 := HeckeWeil.Money.NormLemma.ticomm q4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q43 := HeckeWeil.Money.DB.rpPos _ q4 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q44 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q4)
                                                         have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q44
                                                         have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q45
                                                         have q47 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q46
                                                         have q48 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q47 (r_eq u))
                                                         have q49 := HeckeWeil.Money.protectCut _ q40 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42) (HeckeWeil.Money.DB.logPosLe _ _ q43 q48)
                                                         have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q5) _ _ _ (HeckeWeil.Money.Bridge.right q7) (HeckeWeil.Money.DB.mulPP _ _ q20 q27) q49
                                                         let q52 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
                                                         have q56 := fun (q51 : q52 ≤ 0) => have q55 := (fun (q53 : 0 < q7) => have q54 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q7) q53 :);
                                                           (HeckeWeil.Money.absurdLt _ _ q54 q51 :) :); (HeckeWeil.Money.refuteLt _ _ q55 :)
                                                         let q58 := q52⁻¹
                                                         have q62 := fun (q57 : q58 ≤ 0) => have q61 := (fun (q59 : 0 < q52) => have q60 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q52) q59 :);
                                                           (HeckeWeil.Money.absurdLt _ _ q60 q57 :) :); (HeckeWeil.Money.refuteLt _ _ q61 :)
                                                         let q64 := HeckeWeil.Money.scale 1 q52
                                                         let q65 := HeckeWeil.Money.scale 100 q7
                                                         let q67 := Real.log q5
                                                         let q68 := Real.log q7
                                                         let q69 := Real.log q4
                                                         let q70 := q52 ^ 2
                                                         let q71 := q70⁻¹
                                                         let q72 := HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0 * q71
                                                         let q73 := Real.log q72
                                                         let q74 := Real.log q71
                                                         let q75 := Real.log q52
                                                         let q76 := Real.log q70
                                                         let q77 := -q76
                                                         let q78 := HeckeWeil.Money.scale 2 q75
                                                         let q79 := Real.log q58
                                                         let q80 := -q75
                                                         let q81 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q73
                                                         let q83 := HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0 * (Nat.cast N)⁻¹
                                                         let q84 := q72 + q83
                                                         let q85 := HeckeWeil.Money.scale 2 q72
                                                         let q86 := HeckeWeil.Money.scale 2 q83
                                                         let q90 := Real.log q83
                                                         let q91 := Real.log (Nat.cast N)⁻¹
                                                         let q93 := q6 ^ 100
                                                         let q94 := Real.log (q93 ^ 200000)
                                                         let q95 := Real.log (Nat.cast N)
                                                         let q115 := Real.log q93
                                                         let q124 := HeckeWeil.Money.scale 20480000 q91 + HeckeWeil.Money.scale 20480000 q95
                                                         let q125 := HeckeWeil.Money.scale 20480000 q79 + q124
                                                         let q126 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600000000000 q68
                                                         have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q75)
                                                         have q128 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q127)
                                                         let q129 := HeckeWeil.Money.scale 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1 + HeckeWeil.Money.scale 409600000000000 q7
                                                         let q130 := q129 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)))
                                                         let q131 := HeckeWeil.Money.scale 20480000 q90
                                                         let q132 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 4096000000000 q115
                                                         let q133 := q131 + q132
                                                         let q134 := HeckeWeil.Money.scale 20480000 q94
                                                         let q135 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 q67
                                                         let q136 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q135
                                                         let q137 := q134 + q136
                                                         let q138 := q133 + q137
                                                         let q139 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 q69
                                                         let q140 := q139 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
                                                         let q141 := q140 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q142 := q138 + q141
                                                         have q143 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q128)
                                                         let q144 := HeckeWeil.Money.scale 40960000 q75
                                                         let q145 := q126 + (q144 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                         have q146 := HeckeWeil.Money.payRight _ _ _ q145 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q124 q79 (@HeckeWeil.Money.payLeaf 20480000 20480000 q79))
                                                         have q147 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q146)
                                                         have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q95) _ (HeckeWeil.Money.payLeaf 0 20480000 q91)
                                                         let q150 := HeckeWeil.Money.scale 40960000 q79
                                                         have q151 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q150 _ q149)
                                                         have q152 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q151)
                                                         have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q91) _ (HeckeWeil.Money.payLeaf 0 20480000 q95)
                                                         have q154 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q150 _ q153)
                                                         have q155 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q154)
                                                         let q157 := q150 + (HeckeWeil.Money.scale 0 q91 + HeckeWeil.Money.scale 0 q95)
                                                         let q158 := q145 + q157
                                                         have q159 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1) _
                                                           (HeckeWeil.Money.payLeaf 0 409600000000000 q7)
                                                         have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) _ q159
                                                         have q161 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q160)
                                                         let q162 := HeckeWeil.Money.scale 0 q7
                                                         let q163 := HeckeWeil.Money.scale 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1 + q162
                                                         let q164 := q163 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) + q158
                                                         have q165 := HeckeWeil.Money.payScale 4096000000000 100 (q164 + q142) (q130 + q158 + q142) q7 q161
                                                         have q166 := HeckeWeil.Money.payLeft _ _ _ q137 _ (@HeckeWeil.Money.payRight 4096000000000 q132 _ q131 q115 (@HeckeWeil.Money.payRight 4096000000000 _ _ _ q115
                                                           (@HeckeWeil.Money.payLeaf 4096000000000 4096000000000 q115)))
                                                         have q167 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q166)
                                                         have q170 := HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 20480000 q137 _ q133 q94 (@HeckeWeil.Money.payLeft 20480000 q134 _ q136 q94
                                                           (@HeckeWeil.Money.payLeaf 20480000 20480000 q94)))
                                                         have q172 := HeckeWeil.Money.payLeaf 9660404060688484312124003959232862099871891454580531199999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1393796574908163946345982392040522594123775999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                         have q173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q162 _ q172)
                                                         let q174 := HeckeWeil.Money.scale 40960000 q94
                                                         let q175 := q174 + q136
                                                         let q176 := q133 + q175
                                                         let q177 := q176 + q141
                                                         have q178 := HeckeWeil.Money.payLeft _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q173)
                                                         let q179 := HeckeWeil.Money.scale 9660404060688484312124003959232862099871891454580531199999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1 + q162
                                                         let q180 := q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) + q158
                                                         let q181 := q180 + q177
                                                         have q182 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q181
                                                           (q164 + q177) 1 q178
                                                         have q183 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have q184 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ q183
                                                         have q185 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q184)
                                                         have q186 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 1 q181
                                                           (q179 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) + q158 + q177)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q177 _ q185)
                                                         have q188 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have q189 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q188
                                                         have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q139 _ q189)
                                                         have q191 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q190)
                                                         have q194 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599918080000 (Real.log 1)
                                                         have q195 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q194
                                                         have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q195
                                                         have q197 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q196)
                                                         let q198 := q139 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
                                                         let q199 := q198 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         have q200 := HeckeWeil.Money.payLeft _ _ _ (q176 + q199) _ q197
                                                         have q202 := HeckeWeil.Money.payLeft _ _ _ q175 _ (@HeckeWeil.Money.payRight 20480000 _ q132 q131 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                                         let q203 := q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199897600000 (Real.log 1))) + q158
                                                         have q204 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q199 _ q202)
                                                         have q205 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q205
                                                         have q207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q139 _ q206)
                                                         let q208 := q131 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 4096000000000 q115) + q175
                                                         have q209 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q208 _ q207)
                                                         let q210 := q208 + q199
                                                         let q211 := q208 + (q139 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 225280000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q212 := q203 + q211
                                                         have q213 := HeckeWeil.Money.payScale 20480000 1 (q203 + q210) q212 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q209
                                                         have q214 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
                                                         have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q214
                                                         have q216 := HeckeWeil.Money.payRight _ _ _ (q139 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q215
                                                         have q217 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q208 _ q216)
                                                         have q219 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000 532480000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199897600000 (Real.log 1)) _ q219
                                                         have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q220
                                                         have q222 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q221)
                                                         have q223 := HeckeWeil.Money.payScale 20480000 26 q212 (q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199897600000 (Real.log 1))) + q158 + q211) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q211 _ q222)
                                                         have q224 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199897600000 20480000 (Real.log 1)
                                                         have q225 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q224
                                                         have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
                                                         have q227 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q226)
                                                         have q228 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q223 (HeckeWeil.Money.payLeft _ _ _ q211 _ q227)
                                                         have q231 := HeckeWeil.Money.payLeaf 225280000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q231
                                                         have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q232
                                                         have q234 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q233)
                                                         let q235 := q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199918080000 (Real.log 1))) + q158
                                                         let q236 := q208 + (q198 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q237 := HeckeWeil.Money.payScale 20480000 10 (q235 + q210) (q235 + q236) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q235 _ q234)
                                                         have q238 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199918080000 20480000 (Real.log 1)
                                                         have q239 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q238
                                                         have q240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q239
                                                         have q241 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q240)
                                                         have q242 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q237 (HeckeWeil.Money.payLeft _ _ _ q236 _ q241)
                                                         have q244 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q245 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q244)
                                                         let q246 := q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1)))
                                                         have q247 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q245)
                                                         have q248 := HeckeWeil.Money.payLeaf 430080000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q248
                                                         have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q249
                                                         have q251 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q250)
                                                         let q252 := q126 + (q144 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                         let q253 := q252 + q157
                                                         let q254 := q246 + q253
                                                         let q255 := q198 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q256 := q208 + q255
                                                         let q257 := q254 + q256
                                                         have q258 := HeckeWeil.Money.payScale 20480000 1 (q254 + q236) q257 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q254 _ q251)
                                                         have q259 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q259
                                                         have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q260
                                                         have q262 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q261)
                                                         have q263 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q258 (HeckeWeil.Money.payRight _ _ _ q254 _ q262)
                                                         have q265 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916685210000 40960000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1)) _ q265
                                                         have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q266
                                                         have q268 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q267)
                                                         have q269 := HeckeWeil.Money.payScale 20480000 2 q257 (q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199938560000 (Real.log 1))) + q253 + q256) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q256 _ q268)
                                                         have q270 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199938560000 20480000 (Real.log 1)
                                                         have q271 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q270
                                                         have q272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q271
                                                         have q273 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q179 _ q272)
                                                         have q274 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 (HeckeWeil.Money.payLeft _ _ _ q256 _ q273)
                                                         have q278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 4096000000000 q115) _
                                                           (HeckeWeil.Money.payLeaf 0 20480000 q90)
                                                         have q279 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q278)
                                                         let q280 := q179 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)))
                                                         let q281 := q280 + q253
                                                         have q282 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
                                                         have q283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000 q115) _ q282
                                                         have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q90) _ q283
                                                         have q285 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q284)
                                                         have q286 := HeckeWeil.Money.payRight _ _ _ q280 _ (@HeckeWeil.Money.payRight 20480000 q157 _ q252 q91 (@HeckeWeil.Money.payRight 20480000 _ _ q150 q91
                                                           (@HeckeWeil.Money.payLeft 20480000 _ _ _ q91 (HeckeWeil.Money.payLeaf 0 20480000 q91))))
                                                         let q287 := HeckeWeil.Money.scale 0 q90 + q132
                                                         let q288 := q287 + q175
                                                         let q289 := q288 + q255
                                                         have q290 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q281 _ q285) (HeckeWeil.Money.payLeft _ _ _ q289 _ q286)
                                                         let q292 := q150 + (HeckeWeil.Money.scale 20480000 q91 + HeckeWeil.Money.scale 0 q95)
                                                         have q293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q75)
                                                         have q294 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q293)
                                                         have q295 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q294)
                                                         have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q75) _ q244
                                                         have q297 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q296)
                                                         have q298 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q297)
                                                         have q299 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 20480000 q68
                                                         let q300 := HeckeWeil.Money.scale 20480000 q75 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q301 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q299)
                                                         have q302 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q301)
                                                         have q307 := fun (q303 : 0 < q58) => have q306 := (fun (q304 : q52 ≤ 0) => have q305 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q52) q304 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q305 q303 :) :); (HeckeWeil.Money.refuteLe _ _ q306 :)
                                                         have q310 := HeckeWeil.Money.payRight _ _ _ q287 _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ q136 q174 _
                                                           (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 _ _ q135 _ (@HeckeWeil.Money.payLeaf 0 139379657490816394634598239204052259412377599979520000 _)))
                                                         let q311 := HeckeWeil.Money.scale 0 q69 + (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q312 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600020480000 q68 + q300
                                                         let q313 := q312 + q292
                                                         let q314 := q280 + q313
                                                         have q315 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payLeft _ _ _ q311 _ q310)
                                                         have q316 := HeckeWeil.Money.payLeaf 0 139379657490816394634598239204052259412377599979520000 q69
                                                         have q317 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q316
                                                         have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q317
                                                         have q319 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payRight _ _ _ q288 _ q318)
                                                         have q320 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 q67
                                                         have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q320
                                                         have q322 := HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q321)
                                                         have q323 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payLeft _ _ _ q311 _ q322)
                                                         have q328 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 9660404060688484312124003959232862099871891454580531199999999999999999999999999999999999999999999913910343172768503204075726316900426110781652093027077072436 1
                                                         have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q162 _ q328)
                                                         let q330 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 q67
                                                         let q331 := q287 + (q174 + q330)
                                                         let q332 := q331 + q311
                                                         have q333 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q313 _ q329)
                                                         let q334 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377600000000000 1 + q162
                                                         let q335 := q334 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) + q313 + q332
                                                         have q336 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987579042443048406175743143315091678850206557797291455356 6931 q335
                                                           (q314 + q332) 1 q333
                                                         have q337 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916726170000 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972914553560000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q338 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ q337
                                                         have q339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q338
                                                         have q340 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q334 _ q339)
                                                         let q341 := q334 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 27875931498163278926919647840810451882475519995903999999999999999999999999999999999999999999999999751598968216441929646165364072930103797854765033831279730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) + q313 + q332
                                                         have q342 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987579042443048406175743143315091678850206557797291455356 10000 q335 q341
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q332 _ q340)
                                                         have q343 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972915127000000 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060916152730000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q344 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ q343
                                                         have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q344
                                                         have q346 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q334 _ q345)
                                                         let q347 := q334 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972915127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) + q313 + q332
                                                         have q348 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987580854378595786788873393092201331529578918706091615273 10000 q347 q341
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q332 _ q346)
                                                         have q349 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 1
                                                         have q350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972915127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q162 _ q349)
                                                         have q351 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q313 _ q350)
                                                         let q352 := HeckeWeil.Money.scale 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910621932083484836864995513378834215300476848227077072436 1 + q162
                                                         let q353 := q352 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972915127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)))
                                                         let q354 := q353 + q313
                                                         have q355 := HeckeWeil.Money.payScale 1393796574908163946345982392040522594123775999795199999999999999999999999999999999999999999999999987580854378595786788873393092201331529578918706091615273 6932 q347
                                                           (q354 + q332) 1 q351
                                                         have q356 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ q311 q331 _
                                                           (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 _ _ _ _
                                                           (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ _ _ q189)))
                                                         have q357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q316
                                                         have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q357
                                                         have q359 := HeckeWeil.Money.payRight _ _ _ q354 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q358)
                                                         let q362 := q140 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         have q363 := HeckeWeil.Money.payLeft _ _ _ q362 _ (@HeckeWeil.Money.payRight 20480000 _ _ q287 q94 (@HeckeWeil.Money.payLeft 20480000 q134 q174 q330 q94
                                                           (@HeckeWeil.Money.payLeaf 20480000 20480000 q94)))
                                                         have q364 := HeckeWeil.Money.payRight _ _ _ q353 _ (@HeckeWeil.Money.payRight 20480000 q292 _ q312 q95 (@HeckeWeil.Money.payRight 20480000 _ q124 q150 q95
                                                           (@HeckeWeil.Money.payRight 20480000 _ _ _ q95 (HeckeWeil.Money.payLeaf 0 20480000 q95))))
                                                         have q365 := HeckeWeil.Money.payLeft _ _ _ (q287 + (q134 + q330) + q362) _ q364
                                                         let q367 := q150 + q124
                                                         have q368 := HeckeWeil.Money.payRight _ _ _ (q353 + (q312 + q367)) _ (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 _ _ q362 q67
                                                           (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ _ q287 q67
                                                           (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ q330 q134 q67 q321)))
                                                         have q369 := HeckeWeil.Money.payRight _ _ _ q353 _ (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 q312 _ q367 q68
                                                           (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 _ _ q300 q68
                                                           (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600020480000 139379657490816394634598239204052259412377599979520000 q68)))
                                                         let q370 := q287 + (q134 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q135)) + q362
                                                         let q372 := q163 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)))
                                                         have q373 := HeckeWeil.Money.payRight _ _ _ q372 _ (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377600000000000 _ _ q367 q68
                                                           (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377600000000000 q126 _ q300 q68
                                                           (@HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377600000000000 139379657490816394634598239204052259412377600000000000 q68)))
                                                         let q374 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755200000000000 q68 + q300 + q367
                                                         have q375 := HeckeWeil.Money.payLeaf 9661797857263392476070349941624902622466015230580326399999999999999999999999999999999999999999999913910482552425994020470360915139630163041064470627077072436 139379657490816394634598239204052259412377600000000000 1
                                                         have q376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q162 _ q375)
                                                         have q377 := HeckeWeil.Money.payLeft _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q374 _ q376)
                                                         have q378 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q370 _ q373) q377
                                                         have q379 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875790424430484061757431433150916788502065577972915127000000 17840596158824498513228574618118689204784332800000000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1)) _ q379
                                                         have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q380
                                                         have q382 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q381)
                                                         let q383 := q353 + q374 + q370
                                                         have q384 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377600000000000 128 q383
                                                           (q352 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199959040000 (Real.log 1))) + q374 + q370) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q370 _ q382)
                                                         have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q378 (HeckeWeil.Money.payNeg _ _ _ _ q384)
                                                         let q386 := q126 + q300
                                                         let q387 := q386 + q367
                                                         have q388 := HeckeWeil.Money.payScale 409600000000000 340282366920938463463374607431768211456 (q372 + q387 + q370) q383 (q68 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) q385
                                                         have q393 := fun (q389 : 0 < q52) => have q392 := (fun (q390 : q7 ≤ 0) => have q391 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q7) q390 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q391 q389 :) :); (HeckeWeil.Money.refuteLe _ _ q392 :)
                                                         have q398 := HeckeWeil.Money.payLeaf 139379657490816394634598239204052259412377599979520000 139379657490816394634598239204052259412377599979520000 (Real.log 1)
                                                         have q399 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q398
                                                         have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q399
                                                         have q401 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q129 _ q400)
                                                         have q402 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000 278759314981632789269196478408104518824755199959040000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q403 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ q402
                                                         have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q403
                                                         have q405 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q129 _ q404)
                                                         let q406 := q129 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060915086040000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)))
                                                         let q407 := q406 + q387
                                                         have q408 := HeckeWeil.Money.payScale 139379657490816394634598239204052259412377599979520000 2 (q129 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808265026642886255944661725534907191270362305715127000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) + q387 + q370) (q407 + q370) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q370 _ q405)
                                                         have q409 := HeckeWeil.Money.payRight _ _ _ q287 _ (@HeckeWeil.Money.payRight 139379657490816394634598239204052259412377599979520000 _ q136 q134 _
                                                           (@HeckeWeil.Money.payLeft 139379657490816394634598239204052259412377599979520000 _ _ q135 _ (@HeckeWeil.Money.payLeaf 0 139379657490816394634598239204052259412377599979520000 _)))
                                                         have q410 := HeckeWeil.Money.payRight _ _ _ q407 _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q409)
                                                         have q412 := HeckeWeil.Money.payRight _ _ _ q386 _ (@HeckeWeil.Money.payLeft 20480000 _ q150 q124 q79 (@HeckeWeil.Money.payLeaf 20480000 20480000 q79))
                                                         let q413 := q287 + q137 + q362
                                                         have q414 := HeckeWeil.Money.payLeft _ _ _ q413 _ (HeckeWeil.Money.payRight _ _ _ q406 _ q412)
                                                         have q415 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060915086040000 20480000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ q415
                                                         have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q416
                                                         let q418 := q386 + q125
                                                         have q419 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q129 _ q417)
                                                         let q420 := q129 + (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060915106520000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1))) + q418
                                                         have q421 := HeckeWeil.Money.payScale 20480000 1 (q406 + q418 + q413) (q420 + q413) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q413 _ q419)
                                                         have q422 := HeckeWeil.Money.payRight _ _ _ q420 _ (@HeckeWeil.Money.payLeft 20480000 _ q138 q362 q90 (@HeckeWeil.Money.payLeft 20480000 q287 q133 q137 q90
                                                           (@HeckeWeil.Money.payLeft 20480000 _ q131 q132 q90 (HeckeWeil.Money.payLeaf 0 20480000 q90))))
                                                         have q428 := fun (q423 : q81 < q79) (q424 : 0 < q58) => have q427 := (fun (q425 : q58 ≤ q85) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q58 q79
                                                           (HeckeWeil.Money.Bridge.right q58) _ q85 q81 (@HeckeWeil.Money.Bridge.dyadic _ q72 q73 (@HeckeWeil.Money.Bridge.right q72) 1) q424 q425) q423 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q427 :)
                                                         have q429 := HeckeWeil.Money.DB.scaleSame 134399999999999999999999 0 q71
                                                         have q437 := HeckeWeil.Money.payLeaf 225280000 225280000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q438 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q437
                                                         have q439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q438
                                                         have q440 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q439)
                                                         let q441 := q420 + q142
                                                         have q442 := HeckeWeil.Money.payScale 55000 4096 q441 (q420 + (q138 + q362)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q420 _ q440)
                                                         have q443 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759997951999999999999999999999999999999999999999999999999875808543785957867888733930922013315295789187060915106520000 1046210000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q444 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000 (Real.log 1)) _ q443
                                                         have q445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 139379657490816394634598239204052259412377599979520000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q444
                                                         have q446 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q129 _ q445)
                                                         have q447 := HeckeWeil.Money.payScale 55000 19022 q441 (q130 + q418 + q142) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q142 _ q446)
                                                         have q453 := fun (q63 : q64 = q65 → q29 = q5 → 0 < q52 → q7 ≤ q29 → 0 < q5) (q66 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q67 ≤ q68 → q67 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q69 → q73 = Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) + q74 → q75 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q68 → Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q69 → HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) → HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q74 = q77 → q76 = q78 → q79 = q80 → q81 < q79)
                                                           (q82 : q84 = q84 → q58 < q84 → q85 < q58 → q58 ≤ q86) (q87 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q88 : q5 ≤ q7) (q89 : q90 = Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) + q91) (q92 : q94 ≤ q95) (q96 : q7 ≤ q29)
                                                           (q97 : q29 = q5) (q98 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q69) (q99 : HeckeWeil.Money.scale 4096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q100 : HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q101 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q102 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q103 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q104 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (q105 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) (q106 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q107 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q108 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q109 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           (q110 : Real.log 1 = 0) (q111 : q58 < q84) (q112 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           (q113 : HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                           (q114 : q94 = HeckeWeil.Money.scale 200000 q115) (q116 : q115 = q65) (q117 : q84 = q84) (q118 : q91 = -q95) (q119 : q74 = q77) (q120 : q76 = q78) (q121 : q79 = q80)
                                                           (q122 : q64 = q65) => have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q143) q147 (HeckeWeil.Money.flipEq _ _ q121) :);
                                                           have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q152 (HeckeWeil.Money.payNeg _ _ _ _ q155) (HeckeWeil.Money.weakenEq _ _ q118) :);
                                                           have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q167 (HeckeWeil.Money.flipEq _ _ q116) :); have q169 := (HeckeWeil.Money.stepLL _ _ _ q148
                                                           (HeckeWeil.Money.stepLL _ _ _ q156 q168) :); have q171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 20480000 200000 _ _ q115 q167)
                                                           (HeckeWeil.Money.payRight _ _ _ q164 _ q170) (@HeckeWeil.Money.flipEq q94 _ q114) :); have q187 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q186
                                                           (@HeckeWeil.Money.flipEq _ _ q113) :); have q192 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q177 _ q185) q191 (@HeckeWeil.Money.flipEq _ _ q112) :);
                                                           have q193 := (HeckeWeil.Money.stepLL _ _ _ q171 (HeckeWeil.Money.stepLL _ _ _ q187 q192) :); have q201 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payZero 139379657490816394634598239204052259412377599918080000 _) q200 (HeckeWeil.Money.flipEq _ _ q110) :); have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q204
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q213 q217) (@HeckeWeil.Money.weakenEq _ _ q107) :); have q229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q217 q228
                                                           (@HeckeWeil.Money.weakenEq _ _ q106) :); have q230 := (HeckeWeil.Money.stepLL _ _ _ q201 (HeckeWeil.Money.stepLL _ _ _ q218 q229) :); have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 20480000 q210 q211 _ _ (HeckeWeil.Money.payRight _ _ _ q208 _ q207)) q242 (@HeckeWeil.Money.weakenEq _ _ q103) :);
                                                           have q264 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q247) q263 (@HeckeWeil.Money.weakenEq _ _ q102) :);
                                                           have q275 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q254 _ q262) q274 (@HeckeWeil.Money.weakenEq _ _ q101) :);
                                                           have q276 := (HeckeWeil.Money.stepLL _ _ _ q243 (HeckeWeil.Money.stepLL _ _ _ q264 q275) :); have q277 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q169 q193)
                                                           (HeckeWeil.Money.stepLL _ _ _ q230 q276) :); have q291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q281 _ q279) q290
                                                           (@HeckeWeil.Money.weakenEq q90 _ q89) :); have q360 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q348 q355 q108)
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q359 q98) :); have q361 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q336 q342 q109) q360 :);
                                                           have q366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q354 _ q363) q365 q92 :); have q411 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q370 _ q401) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q408 q410) q87 :); have q452 := (fun (q123 : 0 < q58) =>
                                                           have q308 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q307 q123) :); have q309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q295
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q298 q302) (HeckeWeil.Money.weakenEq _ _ q308) :); have q324 := (q63 q122 q97 (HeckeWeil.Money.protectCut _ q307 q123) q96 :);
                                                           have q325 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q324) :); have q326 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q315 q319) q323 q325 :); have q327 := (HeckeWeil.Money.stepLL _ _ _ q291 (HeckeWeil.Money.stepLL _ _ _ q309 q326) :);
                                                           have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 (HeckeWeil.Money.payLeft _ _ _ q370 _ q369) (@HeckeWeil.Money.Bridge.cmpLe _ q5 q67 (HeckeWeil.Money.Bridge.right q5) _ q7 q68
                                                           (HeckeWeil.Money.Bridge.right q7) q324 q88) :); have q394 := (HeckeWeil.Money.protectCut _ q393 (HeckeWeil.Money.protectCut _ q307 q123) :);
                                                           have q395 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q7) 128 q394 :); have q396 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q388
                                                           (@HeckeWeil.Money.payLeft 409600000000000 _ _ q370 q7 (@HeckeWeil.Money.payLeft 409600000000000 q372 _ q387 q7
                                                           (@HeckeWeil.Money.payLeft 409600000000000 q163 q129 _ q7 q159))) q395 :); have q397 := (HeckeWeil.Money.stepLL _ _ _ q366 (HeckeWeil.Money.stepLL _ _ _ q371 q396) :);
                                                           have q430 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ q307 q123) :); have q431 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q70) q430 :);
                                                           have q432 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q429 q431) :); have q433 := (q66 q87 (@HeckeWeil.Money.Bridge.cmpLe _ q5 q67
                                                           (HeckeWeil.Money.Bridge.right q5) _ q7 q68 (HeckeWeil.Money.Bridge.right q7) q324 q88)
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q324) q432 q308 q98 q99 q100 q101 q102 q103 q104 q105 q108 q109 q110 q112 q113 q119 q120 q121 :); have q434 := (q82 q117 q111
                                                           (HeckeWeil.Money.protectCut _ q428 q433 q123) :); have q435 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q58) _ q86 _
                                                           (@HeckeWeil.Money.Bridge.dyadic _ q83 q90 (@HeckeWeil.Money.Bridge.right q83) 1) q123 q434 :); have q436 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q414
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q421 q422) q435 :); have q448 := (HeckeWeil.Money.stepLL _ _ _ q436 (HeckeWeil.Money.payLe _ _ _ _ _ _ q442 q447 q100) :);
                                                           have q449 := (HeckeWeil.Money.stepLL _ _ _ q397 (HeckeWeil.Money.stepLL _ _ _ q411 q448) :); have q450 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.stepLT _ _ _ q327 q361) q449 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q277 q450) :) :); (HeckeWeil.Money.refuteLt _ _ q452 :)
                                                         let q459 := HeckeWeil.Money.scale 0 q52
                                                         let q460 := HeckeWeil.Money.scale 100 q5 + HeckeWeil.Money.scale 100 q29
                                                         let q461 := q65 + q459 + q460
                                                         have q462 := HeckeWeil.Money.payScale 1 1 q461 (q65 + q64 + q460) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52 (@HeckeWeil.Money.payRight 1 _ q64 q65 q52
                                                           (@HeckeWeil.Money.payLeaf 0 1 q52)))
                                                         have q463 := HeckeWeil.Money.payScale 1 100 q461 (HeckeWeil.Money.scale 200 q7 + q459 + q460) q7 (@HeckeWeil.Money.payLeft 100 _ _ q460 q7 (@HeckeWeil.Money.payLeft 100 q65 _ q459 q7
                                                           (@HeckeWeil.Money.payLeaf 100 100 q7)))
                                                         have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q5) _ (HeckeWeil.Money.payLeaf 0 100 q29)
                                                         have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7 + q459) _ q465
                                                         have q467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 100 100 q5)
                                                         have q468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7 + q459) _ q467
                                                         have q470 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q7 + q459 + (HeckeWeil.Money.scale 200 q5 + HeckeWeil.Money.scale 0 q29))
                                                         have q471 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7) _ (HeckeWeil.Money.payLeaf 0 1 q52)
                                                         have q472 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q5 + HeckeWeil.Money.scale 0 q29) _ q471
                                                         have q478 := fun (q454 : q64 = q65) (q455 : q29 = q5) (q456 : 0 < q52) (q457 : q7 ≤ q29) => have q464 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q463
                                                           (HeckeWeil.Money.weakenEq _ _ q454) :); have q469 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q466 q468 (HeckeWeil.Money.weakenEq _ _ q455) :);
                                                           have q473 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q7 (@HeckeWeil.Money.payLeft 100 q65 _ q64 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
                                                           (@HeckeWeil.Money.payRight 100 _ q460 _ q29 q465) q457 :); have q477 := (fun (q458 : q5 ≤ 0) => have q474 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q5 _
                                                           (@HeckeWeil.Money.payRight 100 _ _ _ q5 q467) (@HeckeWeil.Money.payZero 100 _) q458) q473 :); have q475 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q470 q472 q456) q474 :); have q476 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q464 q469) q475 :);
                                                           (HeckeWeil.Money.crash _ q476 :) :); (HeckeWeil.Money.refuteLe _ _ q477 :)
                                                         let q501 := HeckeWeil.Money.scale 40960000 q68
                                                         let q502 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q501
                                                         let q503 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979222260810000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q502
                                                         let q504 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q503
                                                         let q505 := HeckeWeil.Money.scale 40960000 q76
                                                         let q506 := q505 + HeckeWeil.Money.scale 40960000 q74
                                                         have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 81920000 40960000 q75)
                                                         have q508 := HeckeWeil.Money.payLeft _ _ _ (q150 + q506) _ q507
                                                         let q509 := HeckeWeil.Money.scale 40960000 q73
                                                         let q510 := HeckeWeil.Money.scale 40960000 q67 + HeckeWeil.Money.scale 40960000 q69
                                                         let q511 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q510
                                                         let q512 := q509 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + q511
                                                         let q513 := q512 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q514 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q504 _ q508)
                                                         have q515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 q75 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                           (@HeckeWeil.Money.payLeft 40960000 q150 _ q506 q79 (@HeckeWeil.Money.payLeaf 40960000 40960000 q79))
                                                         have q516 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q504 _ q515)
                                                         let q518 := HeckeWeil.Money.scale 81920000 q79
                                                         let q519 := q518 + q506
                                                         have q520 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 40960000 81920000 q75)
                                                         have q521 := HeckeWeil.Money.payRight _ _ _ q504 _ (HeckeWeil.Money.payLeft _ _ _ q519 _ q520)
                                                         let q522 := q144 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q523 := HeckeWeil.Money.payScale 40960000 2 (q504 + (q522 + q519) + q513) (q504 + (HeckeWeil.Money.scale 122880000 q75 + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + q519) + q513) q75 (HeckeWeil.Money.payLeft _ _ _ q513 _ q521)
                                                         have q524 := HeckeWeil.Money.payRight _ _ _ q522 _ (@HeckeWeil.Money.payRight 40960000 q506 _ q518 q76 (@HeckeWeil.Money.payLeft 40960000 q505 _ _ q76
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 q76)))
                                                         have q525 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q504 _ q524)
                                                         have q527 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q76) _ (HeckeWeil.Money.payLeaf 0 40960000 q74)
                                                         have q528 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q518 _ q527)
                                                         have q529 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q504 _ q528)
                                                         have q530 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q74) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q76)
                                                         have q531 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q518 _ q530)
                                                         have q532 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q504 _ q531)
                                                         let q534 := q518 + (q505 + HeckeWeil.Money.scale 0 q74)
                                                         let q535 := q522 + q534
                                                         have q536 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                         have q537 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q536
                                                         have q538 := HeckeWeil.Money.payLeft _ _ _ q535 _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q537)
                                                         let q539 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q503 + q535
                                                         let q540 := q539 + q513
                                                         have q541 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q540 (q504 + q535 + q513) 1
                                                           (HeckeWeil.Money.payLeft _ _ _ q513 _ q538)
                                                         have q542 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have q543 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1) _ q542
                                                         have q544 := HeckeWeil.Money.payLeft _ _ _ q535 _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q543)
                                                         have q545 := HeckeWeil.Money.payScale 40960000 1 q540
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 81920000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q503 + q535 + q513)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q513 _ q544)
                                                         have q547 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have q548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q547
                                                         have q549 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q548
                                                         have q550 := HeckeWeil.Money.payRight _ _ _ q539 _ (HeckeWeil.Money.payRight _ _ _ q512 _ q549)
                                                         have q554 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                                                         have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979222260810000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q554)
                                                         have q556 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q555
                                                         have q557 := HeckeWeil.Money.payLeft _ _ _ (q512 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q556)
                                                         have q559 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         have q560 := HeckeWeil.Money.payLeft _ _ _ q511 _ (HeckeWeil.Money.payRight _ _ _ q509 _ q559)
                                                         have q561 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q560
                                                         let q562 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q501
                                                         let q563 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979222260810000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q562) + q535
                                                         have q564 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q565 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q564
                                                         have q566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q565
                                                         have q567 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q566
                                                         let q568 := q509 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + q511
                                                         have q569 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q567)
                                                         let q570 := q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q571 := q563 + q570
                                                         have q572 := HeckeWeil.Money.payScale 40960000 1 (q563 + (q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) q571 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q569
                                                         have q573 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))
                                                         have q574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q573
                                                         have q575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q574
                                                         have q576 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q575
                                                         have q577 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q576)
                                                         have q579 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979222260810000 1064960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q580 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q562 _ q579)
                                                         have q581 := HeckeWeil.Money.payLeft _ _ _ q570 _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q580)
                                                         let q582 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223325770000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q562)
                                                         let q583 := q582 + q535
                                                         have q584 := HeckeWeil.Money.payScale 40960000 26 q571 (q583 + q570) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q581
                                                         have q585 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))
                                                         have q586 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q585
                                                         have q587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q586
                                                         have q588 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q587)
                                                         have q591 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q592 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q591
                                                         have q593 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q592
                                                         have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q593
                                                         have q595 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q594)
                                                         let q596 := q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q597 := HeckeWeil.Money.payScale 40960000 10 (q583 + (q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q583 + q596) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q595
                                                         have q598 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
                                                         have q599 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223325770000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q598)
                                                         have q600 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q599
                                                         have q601 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q600)
                                                         have q603 := HeckeWeil.Money.payLeaf 778240000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q604 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q603
                                                         have q605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q604
                                                         have q606 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q605
                                                         let q607 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223325770000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + q501))
                                                         let q608 := q607 + q535
                                                         have q609 := HeckeWeil.Money.payRight _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q606)
                                                         let q610 := q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q611 := HeckeWeil.Money.payScale 40960000 1 (q608 + q610) (q608 + (q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q609
                                                         have q612 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q613 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q612
                                                         have q614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q613
                                                         have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q614
                                                         have q616 := HeckeWeil.Money.payRight _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q615)
                                                         have q617 := HeckeWeil.Money.payRight _ _ _ q607 _ (@HeckeWeil.Money.payLeft 40960000 q522 _ q534 _ (@HeckeWeil.Money.payRight 40960000 _ _ q144 _
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                         let q619 := q144 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q534
                                                         have q620 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223243850000 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q621 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q562 _ q620)
                                                         have q622 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q621)
                                                         let q623 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223243850000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q562) + q619
                                                         have q624 := HeckeWeil.Money.payScale 40960000 2 (q623 + q610) (q582 + q619 + q610) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q622
                                                         have q625 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q624 (@HeckeWeil.Money.payLeft 40960000 _ _ q610 _ (@HeckeWeil.Money.payLeft 40960000 q582 q607 q619 _ q600))
                                                         have q626 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q612
                                                         have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q626
                                                         have q628 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q627
                                                         have q629 := HeckeWeil.Money.payRight _ _ _ q623 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q628)
                                                         let q633 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 q68
                                                         let q634 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223243850000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q633
                                                         let q635 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q634
                                                         have q636 := HeckeWeil.Money.payRight _ _ _ q635 _ (@HeckeWeil.Money.payLeft 40960000 q522 _ q534 _ (@HeckeWeil.Money.payRight 40960000 _ _ q144 _
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                         let q637 := q568 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q638 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 40960000 q68)
                                                         have q639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223243850000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q638
                                                         have q640 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q639
                                                         have q641 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q640)
                                                         have q642 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q637 _ q636) q641
                                                         have q643 := HeckeWeil.Money.payRight _ _ _ q635 _ (@HeckeWeil.Money.payLeft 40960000 q522 _ q534 q75 (@HeckeWeil.Money.payLeft 40960000 q144 _ _ q75
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 q75)))
                                                         have q645 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 q73)
                                                         have q646 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q645)
                                                         let q647 := HeckeWeil.Money.scale 81920000 q75 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         let q648 := q635 + (q647 + q534)
                                                         have q649 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q73) _ q559
                                                         have q650 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q649)
                                                         have q651 := HeckeWeil.Money.payRight _ _ _ q647 _ (@HeckeWeil.Money.payRight 40960000 _ q506 q518 q74 (@HeckeWeil.Money.payRight 40960000 _ _ q505 q74
                                                           (HeckeWeil.Money.payLeaf 0 40960000 q74)))
                                                         let q652 := HeckeWeil.Money.scale 0 q73 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         let q653 := q652 + q511
                                                         have q654 := HeckeWeil.Money.payLeft _ _ _ (q653 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q635 _ q651)
                                                         have q655 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q648 _ q650) q654
                                                         have q657 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q658 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q67 + HeckeWeil.Money.scale 0 q69) _ q657
                                                         have q659 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q652 _ q658)
                                                         let q660 := q647 + q519
                                                         let q661 := q635 + q660
                                                         have q662 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q67) _ (HeckeWeil.Money.payLeaf 0 40960000 q69)
                                                         have q663 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q662
                                                         have q664 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q652 _ q663)
                                                         have q665 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q661 _ q659) (HeckeWeil.Money.payRight _ _ _ q661 _ q664)
                                                         have q666 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q69) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q67)
                                                         have q667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q666
                                                         have q668 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q652 _ q667)
                                                         have q670 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1
                                                         have q671 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q670
                                                         have q672 := HeckeWeil.Money.payLeft _ _ _ q660 _ (HeckeWeil.Money.payLeft _ _ _ q634 _ q671)
                                                         let q673 := q652 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 q67 + HeckeWeil.Money.scale 0 q69))
                                                         let q674 := q673 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q675 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q634 + q660 + q674
                                                         have q676 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921918108 6931 q675 (q661 + q674) 1
                                                           (HeckeWeil.Money.payLeft _ _ _ q674 _ q672)
                                                         have q677 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979223243850000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979219181080000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q677)
                                                         have q679 := HeckeWeil.Money.payLeft _ _ _ q674 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q678)
                                                         let q680 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999958442424930000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q633) + q660 + q674
                                                         have q681 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921918108 10000 q675 q680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q679
                                                         have q682 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220246040000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979222178890000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q683 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q682)
                                                         have q684 := HeckeWeil.Money.payLeft _ _ _ q674 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q683)
                                                         let q685 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220246040000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q633
                                                         let q686 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q685 + q660 + q674
                                                         have q687 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997922217889 10000 q686 q680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q684
                                                         have q688 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1
                                                         have q689 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q688
                                                         have q690 := HeckeWeil.Money.payLeft _ _ _ q660 _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q689)
                                                         let q691 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q685 + q660
                                                         let q692 := q691 + q674
                                                         have q693 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997922217889 6932 q686 q692 1
                                                           (HeckeWeil.Money.payLeft _ _ _ q674 _ q690)
                                                         have q696 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q585
                                                         have q697 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q696
                                                         have q698 := HeckeWeil.Money.payRight _ _ _ q691 _ (HeckeWeil.Money.payRight _ _ _ q673 _ q697)
                                                         let q699 := q673 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q700 := q691 + q699
                                                         have q701 := HeckeWeil.Money.payScale 10000 4096 q700 q692 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) q698
                                                         have q702 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220246040000 179910000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q703 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q702)
                                                         have q704 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q703)
                                                         let q705 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220425950000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q633) + q660
                                                         have q706 := HeckeWeil.Money.payScale 10000 17991 q700 (q705 + q699) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q704
                                                         have q707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q67) _ (HeckeWeil.Money.payLeaf 0 40960000 q69)
                                                         have q708 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q707
                                                         have q709 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q652 _ q708)
                                                         have q711 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q69) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q67)
                                                         have q712 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q711
                                                         have q713 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q652 _ q712)
                                                         let q714 := q652 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q510) + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q715 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220425950000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q638
                                                         have q716 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q715
                                                         have q717 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q716)
                                                         have q720 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220425950000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q554)
                                                         have q721 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q720
                                                         have q722 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q721)
                                                         have q723 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220425950000 81920000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q724 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q723)
                                                         have q725 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q724)
                                                         let q726 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220507870000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q502)
                                                         let q727 := q726 + q660
                                                         have q728 := HeckeWeil.Money.payScale 40960000 2
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220425950000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q502) + q660 + q714) (q727 + q714) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q725
                                                         have q729 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 40960000 _ q511 q652 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q510 _ q657))
                                                         have q730 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q728 (HeckeWeil.Money.payRight _ _ _ q727 _ q729)
                                                         have q731 := HeckeWeil.Money.payRight _ _ _ q726 _ (@HeckeWeil.Money.payRight 40960000 _ q519 q647 q79 (@HeckeWeil.Money.payLeft 40960000 q150 q518 q506 q79
                                                           (@HeckeWeil.Money.payLeaf 40960000 40960000 q79)))
                                                         let q732 := q653 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q733 := q647 + (q150 + q506)
                                                         have q734 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220507870000 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q735 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q734)
                                                         have q736 := HeckeWeil.Money.payLeft _ _ _ q732 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q735)
                                                         let q737 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220548830000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q502) + q733
                                                         have q738 := HeckeWeil.Money.payScale 40960000 1 (q726 + q733 + q732) (q737 + q732) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q736
                                                         have q739 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 40960000 q652 _ q511 q73 (@HeckeWeil.Money.payLeft 40960000 _ q509 _ q73
                                                           (HeckeWeil.Money.payLeaf 0 40960000 q73)))
                                                         have q740 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q738 (HeckeWeil.Money.payRight _ _ _ q737 _ q739)
                                                         have q742 := HeckeWeil.Money.payLeaf 409600000 368640000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q743 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q742
                                                         have q744 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q743
                                                         have q745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q744
                                                         have q746 := HeckeWeil.Money.payRight _ _ _ q737 _ (HeckeWeil.Money.payRight _ _ _ q512 _ q745)
                                                         let q747 := q737 + q513
                                                         have q748 := HeckeWeil.Money.payScale 90000 4096 q747 (q737 + (q512 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 778240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q746
                                                         have q749 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979220548830000 1711980000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q750 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985596814406548 1 + HeckeWeil.Money.scale 40960000
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q749)
                                                         have q751 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q750)
                                                         have q752 := HeckeWeil.Money.payScale 90000 19022 q747 (q504 + q733 + q513) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q751
                                                         have q758 := fun (q479 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           (q480 : q67 ≤ q68) (q481 : q67 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q69) (q482 : q73 = Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) + q74) (q483 : q75 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q68) (q484 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q69) (q485 : HeckeWeil.Money.scale 4096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q486 : HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q487 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q488 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q489 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q490 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (q491 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) (q492 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                           (q493 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q494 : Real.log 1 = 0) (q495 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           (q496 : HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                           (q497 : q74 = q77) (q498 : q76 = q78) (q499 : q79 = q80) => have q517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q514) q516
                                                           (HeckeWeil.Money.flipEq _ _ q499) :); have q526 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q523 q525 (HeckeWeil.Money.flipEq _ _ q498) :);
                                                           have q533 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q529 (HeckeWeil.Money.payNeg _ _ _ _ q532) (HeckeWeil.Money.weakenEq _ _ q497) :);
                                                           have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q545 (@HeckeWeil.Money.flipEq _ _ q496) :); have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q513 _ q544) q550 (@HeckeWeil.Money.flipEq _ _ q495) :); have q552 := (HeckeWeil.Money.stepLL _ _ _ q533 (HeckeWeil.Money.stepLL _ _ _ q546 q551) :);
                                                           have q553 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q517 q526) q552 :); have q558 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payZero 40960000 _) q557 (HeckeWeil.Money.flipEq _ _ q494) :); have q578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q563 _ q561)
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q572 q577) (@HeckeWeil.Money.weakenEq _ _ q491) :); have q589 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q577
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q584 q588) (@HeckeWeil.Money.weakenEq _ _ q490) :); have q590 := (HeckeWeil.Money.stepLL _ _ _ q558 (HeckeWeil.Money.stepLL _ _ _ q578 q589) :);
                                                           have q602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q583 _ (@HeckeWeil.Money.payRight 40960000 _ _ q568 _
                                                           (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ q566))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q597 q601) (@HeckeWeil.Money.weakenEq _ _ q489) :);
                                                           have q618 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q611 q616) (HeckeWeil.Money.payLeft _ _ _ q610 _ q617) (@HeckeWeil.Money.flipEq _ _ q488) :);
                                                           have q630 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q629 (@HeckeWeil.Money.flipEq _ _ q487) :); have q631 := (HeckeWeil.Money.stepLL _ _ _ q602
                                                           (HeckeWeil.Money.stepLL _ _ _ q618 q630) :); have q632 := (HeckeWeil.Money.stepLL _ _ _ q553 (HeckeWeil.Money.stepLL _ _ _ q590 q631) :);
                                                           have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q642 (HeckeWeil.Money.payLeft _ _ _ q637 _ q643) (@HeckeWeil.Money.flipEq q75 _ q483) :);
                                                           have q656 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q648 _ q646) q655 (@HeckeWeil.Money.weakenEq q73 _ q482) :);
                                                           have q669 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q665 (HeckeWeil.Money.payRight _ _ _ q661 _ q668) (@HeckeWeil.Money.flipEq q67 _ q481) :); have q694 := (HeckeWeil.Money.stepTT _ _ _
                                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q676 q681 q493) (HeckeWeil.Money.payLt _ _ _ _ _ _ q687 q693 q492) :); have q695 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q644 q656) (HeckeWeil.Money.stepLT _ _ _ q669 q694) :); have q710 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 40960000 _ q699 q705 _ (@HeckeWeil.Money.payRight 40960000 _ _ q673 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ q548)))
                                                           (HeckeWeil.Money.payRight _ _ _ q705 _ q709) q484 :); have q718 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q705 _ q713) q717 q480 :);
                                                           have q719 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q701 q706 q485) (HeckeWeil.Money.stepLL _ _ _ q710 q718) :); have q757 := (fun (q500 : q79 ≤ q81) =>
                                                           have q741 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q732 _ q731) q740 q500 :); have q753 := (HeckeWeil.Money.stepLL _ _ _ q741
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q748 q752 q486) :); have q754 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q722 q730 q479) q753 :);
                                                           have q755 := (HeckeWeil.Money.stepTL _ _ _ q695 (HeckeWeil.Money.stepLL _ _ _ q719 q754) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q632 q755) :) :);
                                                           (HeckeWeil.Money.refuteLe _ _ q757 :)
                                                         have q763 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q84 + HeckeWeil.Money.scale 2 q58) _ (@HeckeWeil.Money.payLeft 2 q85 _ q86 q72 (@HeckeWeil.Money.payLeaf 2 2 q72))
                                                         have q764 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q72) _ (HeckeWeil.Money.payLeaf 2 2 q83)
                                                         have q765 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q84 + HeckeWeil.Money.scale 2 q58) _ q764
                                                         let q767 := HeckeWeil.Money.scale 4 q83
                                                         have q768 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q84) _ (HeckeWeil.Money.payLeaf 0 2 q58)
                                                         have q769 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q72 + q767) _ q768
                                                         have q770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q58) _ (HeckeWeil.Money.payLeaf 0 2 q84)
                                                         have q771 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q72 + q767) _ q770
                                                         let q773 := q85 + q767
                                                         let q774 := HeckeWeil.Money.scale 2 q84
                                                         let q775 := q774 + HeckeWeil.Money.scale 0 q58
                                                         have q776 := HeckeWeil.Money.payScale 1 2 (q773 + q775) (HeckeWeil.Money.scale 4 q72 + q767 + q775) q72 (@HeckeWeil.Money.payLeft 2 _ _ _ q72
                                                           (@HeckeWeil.Money.payLeft 2 q85 _ q767 q72 (@HeckeWeil.Money.payLeaf 2 2 q72)))
                                                         have q781 := fun (q759 : q84 = q84) (q760 : q58 < q84) (q761 : q85 < q58) => have q766 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q84
                                                           (@HeckeWeil.Money.payLeft 2 _ _ _ q84 (@HeckeWeil.Money.payLeaf 0 2 q84))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q763 q765) (HeckeWeil.Money.weakenEq _ _ q759) :);
                                                           have q772 := (HeckeWeil.Money.stepLT _ _ _ q766 (HeckeWeil.Money.payLt _ _ _ _ _ _ q769 q771 q760) :); have q777 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q776
                                                           (@HeckeWeil.Money.payRight 1 q775 _ q773 q58 (@HeckeWeil.Money.payRight 1 _ _ q774 q58 (@HeckeWeil.Money.payLeaf 0 1 q58))) q761 :); have q780 := (fun (q762 : q86 < q58) =>
                                                           have q778 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q83 (@HeckeWeil.Money.payLeft 2 _ q773 _ q83 (@HeckeWeil.Money.payRight 2 q86 q767 q85 q83
                                                           (HeckeWeil.Money.payLeaf 2 2 q83)))) (@HeckeWeil.Money.payRight 1 _ _ _ q58 (@HeckeWeil.Money.payRight 1 _ _ q774 q58 (@HeckeWeil.Money.payLeaf 1 1 q58))) q762 :);
                                                           have q779 := (HeckeWeil.Money.stepTT _ _ _ q772 (HeckeWeil.Money.stepTT _ _ _ q777 q778) :); (HeckeWeil.Money.crash _ q779 :) :); (HeckeWeil.Money.refuteLt _ _ q780 :)
                                                         have q782 := HeckeWeil.Money.DB.scaleSame 6399999999999999999999 0 ((Nat.cast N)⁻¹)
                                                         have q783 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q43 q48)
                                                         have q784 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                         have q785 := HeckeWeil.Money.NormLemma.tr _ _ _ q784 (HeckeWeil.Money.NormLemma.rpnat q6 99)
                                                         have q786 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) q785
                                                         have q787 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                         have q788 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                                                         have q789 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q787 q788)
                                                         have q790 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q786 q789
                                                         have q791 := HeckeWeil.Money.NormLemma.tr _ _ _ q790 (HeckeWeil.Money.NormLemma.rpnat q93 199999)
                                                         have q792 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100) * A)) :) _ (HeckeWeil.Money.Translate.rpowN
                                                           (P u) (100 * A)) q791
                                                         have q793 := HeckeWeil.Money.Translate.r_le _ _ _ _ q792 (HeckeWeil.Money.NormLemma.rr (Nat.cast N))
                                                         have q794 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q783) (HeckeWeil.Money.Translate.yes _ _ q793 fine)
                                                         have q795 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (Nat.cast N)) q794
                                                         have q796 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q782 q795)
                                                         have q797 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q783) (HeckeWeil.Money.Translate.yes _ _ q793 fine)
                                                         have q798 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q47 (r_eq u))
                                                         have q799 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q43 q48) q798
                                                         have q800 := HeckeWeil.Money.LogConst.powBound 20 1 4096 17991 rfl
                                                         have q801 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                         have q802 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
                                                         have q803 := HeckeWeil.Money.LogConst.splitLog 1409286143 1 26 20 rfl
                                                         have q804 := HeckeWeil.Money.LogConst.splitLog 134399999999999999999999 95367431640624 1 1409286143 rfl
                                                         have q805 := HeckeWeil.Money.LogConst.splitLog 67108863 1 26 0 rfl
                                                         have q806 := HeckeWeil.Money.LogConst.splitLog 6399999999999999999999 95367431640624 1 67108863 rfl
                                                         have q807 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                         have q808 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                         have q809 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                         have q810 := HeckeWeil.Money.NormLemma.tr _ _ _ q807 (HeckeWeil.Money.NormLemma.tr _ _ _ q808 q809)
                                                         have q811 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q810
                                                         have q812 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q811
                                                         have q813 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                         have q814 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q812 q813)
                                                         have q815 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q814
                                                         have q816 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                                         have q817 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                         have q818 := HeckeWeil.Money.NormLemma.ticomm q7 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                         have q819 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q817 q818) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                         have q820 := HeckeWeil.Money.NormLemma.tr _ _ _ q819 (HeckeWeil.Money.NormLemma.rpnat q52 1)
                                                         have q821 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q7 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) q820
                                                         have q822 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 20) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q821)
                                                         have q823 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 21 (L u ^ 2 :)) q822
                                                         have q824 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q815 q816) q823
                                                         have q825 := HeckeWeil.Money.NormLemma.tr _ _ _ q824 (@HeckeWeil.Money.NormLemma.tr _ _ q72 (@HeckeWeil.Money.NormLemma.tiass' _ _ q71) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q71 q71
                                                           (@HeckeWeil.Money.NormLemma.qp_mul 6399999999999999999999 0 20 0 134399999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q71)))
                                                         have q826 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * (Nat.cast N)⁻¹) _ (HeckeWeil.Money.Translate.rdiv r0 (Nat.cast N))
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q815 q816) (@HeckeWeil.Money.NormLemma.rr _))
                                                         have q827 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q825 q826
                                                         have q828 := HeckeWeil.Money.NormLemma.tr _ (1 * (q7 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) (@HeckeWeil.Money.NormLemma.tr _ _ q58
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q58 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.co _ _ q52 (HeckeWeil.Money.NormLemma.tr _ _ _ q817 q818)))
                                                           (@HeckeWeil.Money.NormLemma.ti1' q58))
                                                         have q829 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q827 q828
                                                         have q831 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                         have q834 := fun (q1 : ¬q3 ≤ 1 / L u) => have q830 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q829 q1) :); have q832 := (HeckeWeil.Money.protectCut _ q453
                                                           (HeckeWeil.Money.protectCut _ q478) (HeckeWeil.Money.protectCut _ q758) (HeckeWeil.Money.protectCut _ q781) (@HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                           (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 2) HeckeWeil.Money.DB.onePos q19) q49 q796 q797 q799 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42)
                                                           (@HeckeWeil.Money.DB.logPosLe _ q4 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q26 (t_big u))) q800 q801 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                           (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) q802 q803 q804 q805 q806 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q830 (@Real.log_exp _) q831
                                                           (HeckeWeil.Money.DB.powLog q93 200000) (HeckeWeil.Money.DB.powLog q6 100) (HeckeWeil.Money.NormLemma.rr q84) (Real.log_inv (Nat.cast N)) (Real.log_inv q70)
                                                           (HeckeWeil.Money.DB.powLog q52 2) (Real.log_inv q52) (HeckeWeil.Money.DB.mulScale 99 0 q7) :); have q833 := (HeckeWeil.Money.protectCut _ q56
                                                           (HeckeWeil.Money.protectCut _ q62 q832) :); (HeckeWeil.Money.badPair _ _ q50 q833 :)
                                                         exact Classical.byContradiction q834)
  unfold label
  generalize W.probe = p at h ⊢
  dsimp only
  (suffices q0 : ∀ (capture : ℕ), Nat.cast ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊ ≤ OfNat.ofNat (nat_lit 21) / L u ^ OfNat.ofNat (nat_lit 2) * Nat.cast (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat
     (nat_lit 2)))) → ∀ (capture_1 : Type) (p : Port capture_1 (Fin (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat (nat_lit 2)))))) {x y : capture_1}, (p.get x).val ≤ (p.get y).val + ⌈Nat.cast
     (nat_lit 20) * s * Nat.cast capture⌉₊ → tilt N ((bucketStd N (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat (nat_lit 2)))) ∘ p.get) y) ≤ tilt N ((bucketStd N (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat
     (nat_lit 2)))) ∘ p.get) x) + OfNat.ofNat (nat_lit 1) / L u from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q5 := band q4 s
      let q6 := fixed ℝ
      let q7 := 20 * std s
      let q8 : (Hy ℝ) := hnatCast q4
      let q9 := q7 * q8
      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
      let q22 := k u q4 s
      let q23 : (Hy ℝ) := hnatCast q22
      have q24 := @instMulHy._proof_1 ℝ Real.instMul (std (21 / L u ^ 2) :) q23
      let q36 := D.S
      let q40 := Probe u q4 s
      let q46 := HP q36 q40
      let q65 := HFin q22
      let q69 := hval (ieval (hpGet p) y)
      let q87 := bucket N q22
      have q88 := @icomp._proof_1 q36 q65 (fixed (Fin N)) q87 (hpGet p)
      have q118 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ s)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q1) q10 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (std (21 / L u ^ 2) :) _ ((fun i => 21 / L u ^ 2 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 ℝ (21 / L u ^ 2 :)) :); have q116 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 i)) q11 q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q9) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈Nat.cast 20 * s * Nat.cast
        (q2 i)⌉₊) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast q5) _
        (fun i => Nat.cast ⌈Nat.cast 20 * s * Nat.cast (q2 i)⌉₊) (@Transfer.Prog.models_empty q1) q19 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q12 :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => upDy (Nat.cast (q2 i) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q22) _ q26 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q23 _ ((fun i => Nat.cast (upDy (Nat.cast (q2 i) * (s * L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) q28 q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (std
        (21 / L u ^ 2) * q23 :) _ (fun i => 21 / L u ^ 2 * Nat.cast (upDy (Nat.cast (q2 i) * (s * L u ^ 2))) :) q20 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q29) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :);
        have q115 := (fun (q32 : Reidx q1) (q33 : (∀ (i : ShelfModel.Sample), Nat.cast ⌈Nat.cast 20 * s * Nat.cast (q2 (q32.run i))⌉₊ ≤ 21 / L u ^ 2 * Nat.cast (upDy (Nat.cast (q2 (q32.run i)) * (s * L u ^ 2))) :)) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => upDy (Nat.cast (q2 (q32.run i)) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4
        (s * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q1 _ _ _ q2 q3 q32))) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :);
        have q113 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q32.stage q36 q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _ q34 (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run i)) * (s * L u ^ 2))) :) q37 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q41 :); have q112 := (fun (q43 : Reidx q32.stage) (q44 : ((i : ShelfModel.Sample) → Port (q34 (q43.run i)) (Fin (upDy (Nat.cast (q2 (q32.run (q43.run i))) * (s * L u ^ 2)))) :)) (q45 : Rep q43.stage p q44) =>
        have q110 := (fun (q47 : Reidx q43.stage) (q48 : (i : ShelfModel.Sample) → q34 (q43.run (q47.run i))) (q49 : Rep q47.stage x q48) => have q108 := (fun (q50 : Reidx q47.stage) (q51 : (i : ShelfModel.Sample) → q34 (q43.run (q47.run
        (q50.run i)))) (q52 : Rep q50.stage y q51) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q32) q43) q47) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q32.run (q43.run
        (q47.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q22 _ (fun i => upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run i))))) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q50.stage) q55 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q35 q43) q47) q50 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _ (fun i => q34 (q43.run (q47.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q57 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run i))))) * (s * L u ^ 2))) :) q58 (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q46 _ p _ (fun i => q44 (q47.run (q50.run i))) q59 (Rep.reidx (@Rep.reidx _ q46 _ p q44 q45 q47) q50) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q36 q40 p) _ q60 :); have q62 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q36 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q36) q40) (hpGet p) ((fun i => ⟨⟨PUnit.unit, q34 (q43.run (q47.run (q50.run i)))⟩, Fin (upDy (Nat.cast (q2
        (q32.run (q43.run (q47.run (q50.run i))))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q44 (q47.run (q50.run i))).get) q59 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q36 _ x _ (fun i => q48 (q50.run i)) q62 (Rep.reidx q49 q50) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (hpGet p) x) _ q63 :); have q66 := (@Transfer.Prog.models_push q50.stage
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q22) (ieval (hpGet p) x) ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q32.run (q43.run (q47.run
        (q50.run i))))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q44 (q47.run (q50.run i))).get (q48 (q50.run i))) q56 q64 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q22 (ieval
        (hpGet p) x)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval (hpGet p) x)) _ (fun i => ((q44 (q47.run (q50.run i))).get (q48 (q50.run i))).val)
        (@Transfer.Prog.models_empty q50.stage) q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ y _ q51 q62 q52 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (hpGet p) y) _ q70 :);
        have q72 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q22) (ieval (hpGet p) y) ((fun i => ⟨PUnit.unit, upDy (Nat.cast
        (q2 (q32.run (q43.run (q47.run (q50.run i))))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q44 (q47.run (q50.run i))).get (q51 i)) q56 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q22 (ieval (hpGet p) y)) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q69 _ (fun i => ((q44 (q47.run (q50.run i))).get (q51 i)).val) (@Transfer.Prog.models_empty q50.stage) q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
        (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ s)) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q50.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run i)))))) q76 (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q54) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i =>
        Nat.cast 20 * s * Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q9) _ q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run i)))))⌉₊) q74 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q69 q5) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q69 + q5) _ (fun i => ((q44 (q47.run (q50.run i))).get (q51 i)).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q32.run
        (q43.run (q47.run (q50.run i)))))⌉₊) q68 q82 :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :); have q107 := (fun (q85 : Reidx q50.stage) (q86 : ∀ (i : ShelfModel.Sample), ((q44 (q47.run (q50.run
        (q85.run i)))).get (q48 (q50.run (q85.run i)))).val ≤ ((q44 (q47.run (q50.run (q85.run i)))).get (q51 (q85.run i))).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run (q85.run i))))))⌉₊) =>
        have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run (q85.run i)))))) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q85.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ _ _ q53 q85))) :);
        have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _ (fun i => q34 (q43.run (q47.run (q50.run (q85.run i)))))
        (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q57 q85) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q65 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run
        (q85.run i)))))) * (s * L u ^ 2))) :) q91 q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q92 (@Transfer.tr_std q85.stage Type (Fin N)) :);
        have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi1 q22) _ q89 :); have q95 := (@Transfer.Prog.models_push q85.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q65 (fixed
        (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q36) q65) (fixed (Fin N))) q87 ((fun i => ⟨⟨⟨PUnit.unit, q34 (q43.run (q47.run (q50.run (q85.run i))))⟩, Fin (upDy (Nat.cast (q2 (q32.run
        (q43.run (q47.run (q50.run (q85.run i)))))) * (s * L u ^ 2)))⟩, Fin N⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd N (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run
        (q85.run i)))))) * (s * L u ^ 2))) :) q93 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q36 q65 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q92 (@Rep.reidx _ q46 _ p _ (Rep.reidx
        (@Rep.reidx _ q46 _ p q44 q45 q47) q50) q85)) :); have q97 := (@Transfer.Prog.models_push q85.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q36 q65)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q65 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q36) q65) (fixed (Fin N))) q87) (hpGet p) ((fun i =>
        ⟨⟨⟨⟨PUnit.unit, q34 (q43.run (q47.run (q50.run (q85.run i))))⟩, Fin (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run (q85.run i)))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run
        (q50.run (q85.run i)))))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q44 (q47.run (q50.run (q85.run i)))).get) q95 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q34 (q43.run (q47.run (q50.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q57 q85) :);
        have q99 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr q36 (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q36) (icomp q87
        (hpGet p)) (fun i => ⟨PUnit.unit, q34 (q43.run (q47.run (q50.run (q85.run i))))⟩) (fun i => bucketStd N (upDy (Nat.cast (q2 (q32.run (q43.run (q47.run (q50.run (q85.run i)))))) * (s * L u ^ 2))) ∘ (q44 (q47.run (q50.run
        (q85.run i)))).get :) q98 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q97) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q36 _ y _ (fun i => q51 (q85.run i)) q99 (Rep.reidx q52 q85) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ x _ (fun i => q48 (q50.run (q85.run i))) q100 (Rep.reidx (Rep.reidx q49 q50) q85) :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ => tilt N
        (ρ.1.1.2 ρ.1.2) ≤ tilt N (ρ.1.1.2 ρ.2) + 1 / L u) _ _ q101 :); have q105 := (fun (q103 : ShelfModel.Sample) => q0 _ (q33 (q43.run (q47.run (q50.run (q85.run q103))))) _ _ (q86 q103) :); (Transfer.doneBase q85.stage _
        (Transfer.finish _ _ q102 q105) :) :); (Transfer.dischargeProof _ _ _ h _ q84 q107 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q35 q43) q47) q108 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q35 q43) q110 :) :);
        (Transfer.discharge _ _ q46 _ _ q42 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32.stage (Type 1) Type) q113 :) :); (Transfer.dischargeProof _ _ _ bh _ q31 q115 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q116 :)
      exact Transfer.doneClose _ _ q118); clear x y bh p h; intro capture bh capture p x y h)
  refine (bucket_bound _ _ (21 / u.L ^ 2) ?_).trans (add_le_add le_rfl c)
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl bh)

end OAI.NumberTheory.ShaFiniteness.Jets
