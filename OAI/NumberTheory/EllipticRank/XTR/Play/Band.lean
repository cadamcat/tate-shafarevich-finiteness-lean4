-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Find
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

/-- Positive normalized variance proxy. -/
structure Fuel where
  val : ℝˢ
  pos : 0 < val
  high : accuracy.Mod val
  low : ¬accuracy.Tiny val

theorem fuel_spec (f : Fuel) :
    0 < f.val ∧ accuracy.Mod f.val ∧ ¬accuracy.Tiny f.val :=
  ⟨f.pos,f.high,f.low⟩

def Fuel.constant (f : Fuel) (E : Lab C) : E.Ray := E.const f.val (by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 _
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       let q5 := Q 503000000
                                                                       let q6 := Tropic.Step.zero q4
                                                                       have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _))
                                                                         (Tropic.Step.of_zero q4 q5 true q2)
                                                                       let q9 := Tropic.Step.one q4
                                                                       have q10 := Tropic.Step.cmp_link q4 (Scale.v accuracy) q5 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                                       have q11 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 510000000 rfl
                                                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q9) (@Iff.refl _) (Q_gap q11)
                                                                       let q13 := Tropic.Step.cost q4 (Scale.v accuracy)
                                                                       have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h =>
                                                                         Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 3 (Q 510000000) 11 rfl rfl
                                                                       have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h =>
                                                                         Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 1 q9 11 rfl rfl
                                                                       have q17 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                                                       have q18 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q17)
                                                                       have q19 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                          (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2
                                                                         (Scale.v accuracy))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                       have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q12 q10 _ q18 q19
                                                                       have q23 := fun (q21 : Tropic.Good q4 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q4 true true f.val) (Tropic.Op.ltNot q4 q6 f.val) (@And.left _ _
                                                                         (@fuel_spec f)) (Tropic.Step.of_zero q4 f.val true q21)
                                                                       let q25 := Tropic.Step.two q4
                                                                       have q28 := fun (q26 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q26)
                                                                       have q35 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h =>
                                                                         Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 0 q13 11 rfl rfl
                                                                       have q36 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h =>
                                                                         Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 2 (Scale.v accuracy) 11 rfl rfl
                                                                       have q37 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                                                       have q40 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q9 _ q16 1 2
                                                                         (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl)
                                                                         (@Tropic.Op.subRow q4 _ _)))
                                                                       have q41 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h =>
                                                                         Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 6 (Tropic.Op.sub q4 2 (Scale.v accuracy)) 11 rfl rfl
                                                                       have q42 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v accuracy))) (Tropic.Op.leSub q4 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                                                                       have q45 := fun (q39 : ¬Tropic.Promo q4 true q9 (Scale.v accuracy)) => have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q41 q42) :);
                                                                         (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => q9) fun h => Scale.v accuracy))
                                                                                                    (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 510000000) fun h => f.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2
                                                                            (Scale.v accuracy))) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                            (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 1
                                                                            (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                       have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                                       have q47 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q16 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q25 _ _ q46 q10) (@Tropic.Mag.leftMark q4 _ q5 _ q17)
                                                                       have q53 := fun (q1 : ¬Scale.Mod G f.val) => have q34 := (fun (q24 : Tropic.Cmp q4 q25 q13 q9) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (@Tropic.spot_intro q4 _ 0 q13 11 rfl rfl) _ _ q16 q24 q28 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                                                                         (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q16))) _ q29 :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q13 11 rfl rfl) _ q30
                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q16 (And.left (@And.right _ _
                                                                         (@fuel_spec f))) q23 q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q10 _ q32
                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q38 := (Tropic.Mag.weak _ _ _ q25 _ _ q35 _ _ q36
                                                                         (Tropic.Step.cost_ub _ _ q34) q28 q37 :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _
                                                                         (@Tropic.Mag.ofOne q4 _ _ q16))) _ (Tropic.Mag.plus _ _ _ _ q38 _ q47) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q13 11 rfl rfl) _ q48
                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q16 (And.left (@And.right _ _
                                                                         (@fuel_spec f))) q23 q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q10 _ q50
                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q51) :)
                                                                       exact Classical.byContradiction q53))

namespace Deck

/-- Good slice at spare variance: inverse fraction cost moderate at δ,
score window (normalized) narrow around appreciable fuel at accuracy. -/
structure Band (d : Deck E) where
  i : ℤˢ
  j : ℤˢ
  slice : Slice d.bay (d.raw plus) (d.raw (rev plus)) i j
  wide : (width (d.raw plus) i j)⁻¹ ≼ₐ[dGoal G] 1
  fuel : Fuel
  center : fuel.val = divisor.val*i
  narrow : divisor.val*j =ₐ[accuracy.v] fuel.val

private abbrev bins := QN 503500000

def grid (n : ℕˢ) : ℤˢ :=
  hfloor (((Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ))/divisor.val)

theorem legal_grid : Legal grid := by unfold grid; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Q 2000)⁻¹) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
  ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (2 * catchMax)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (legal_auto δ J)))))))) (legal_auto divisor.val J))))

private theorem grid_floor (n) :
    divisor.val * grid n ≤ (Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ) ∧
    (Q 2000)⁻¹ + 2*catchMax*(n / δ : ℝˢ) < divisor.val * grid n + divisor.val := by
  unfold grid; (set_option backward.isDefEq.respectTransparency false in
                let q2 := fixed ℝ
                let q3 := divisor.val
                let q4 := (Q 2000)⁻¹
                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q6 := 2 * catchMax
                let q7 : (Hy ℝ) := hnatCast n
                let q8 := q7 / δ
                let q9 := q6 * q8
                let q10 := q4 + q9
                let q11 := q10 / q3
                let q12 : (Hy ℝ) := hintCast (hfloor q11)
                let q13 := q3 * q12
                let q14 := q13 + q3
                have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q16 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
                let q17 := Tropic.Step.zero q16
                let q18 := Q 506000000
                let q19 : (Hy ℝ) := hnatCast (QN 506000000)
                let q21 := Tropic.Step.two q16
                have q22 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
                let q23 := Q 503500000
                let q24 := Tropic.Step.one q16
                have q25 := @Iff.mp _ (¬Tropic.Cmp q16 q23 q18 q24) (@Iff.refl _) (Q_gap q22)
                let q26 : (Hy ℝ) := (hnatCast N)⁻¹
                let q29 := K ^ 2
                let q30 := q29⁻¹
                let q31 := dry.val
                let q32 := Q 507000000
                have q33 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
                have q34 := @Iff.mp _ (¬Tropic.Cmp q16 q18 q32 q24) (@Iff.refl _) (Q_gap q33)
                have q35 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩)
                  (⟨1, 0, 0⟩) rfl
                let q36 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q31 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                let q37 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q36
                have q38 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q37
                have q39 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q35 q38
                have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q31 q30) (Tropic.X.NF.atom q16 q31) (Tropic.X.NF.atom q16 q30) q39
                have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q16 q31 q30) dry_val)
                have q43 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q45 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q46 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q30 (nat_lit 1)
                  (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
                have q47 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q45 q46
                have q50 := Tropic.Step.square q16 q32 q29 (Tropic.Op.powTwo q16 q32)
                have q51 := Iff.mpr (Tropic.Step.inv_good q16 q29 q30 rfl true false) q50
                have q54 := fun (q28 : ¬Tropic.Cmp q16 q21 q30 q31) => have q42 := (Tropic.X.D.small q16 true q30 true q31 q37 (Tropic.X.NF.atom q16 q31) q28 :); have q44 := (Tropic.X.D.negate q16 true q30 q37 (@Cash.Proof.leaf
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q36) q42 q43 :); have q48 := (Tropic.X.D.plus _ _ _ _ _ _ q44 (Tropic.X.D.good _ _ q30 _ _ _ q40 q41) q47 :); have q49 := (Tropic.X.D.doneNeg _ _ _ _ _ q48
                  (Tropic.X.NF.atom q16 q30) q35 :); have q52 := (Iff.mp (Tropic.Step.inv_good q16 q29 q30 rfl false false) (Tropic.Step.sign_zero _ _ q51 q49) :);
                  (Tropic.Step.prod_nz q16 q32 q32 q29 (Tropic.Op.powTwo q16 q32) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34) q52 :)
                have q57 := fun (q55 : Tropic.Good q16 false false q30) => Tropic.Step.prod_nz q16 q32 q32 q29 (Tropic.Op.powTwo q16 q32) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34) (@Iff.mp _ _
                  (Tropic.Step.inv_good q16 q29 q30 rfl false false) q55)
                have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q57
                let q60 := Tropic.Op.mul q16 q31 q26
                let q61 := Tropic.Op.inv q16 q3
                let q63 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q64 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q63
                have q65 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q3 _ _ _ 1 q64
                have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
                let q67 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q67
                let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q63
                let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 (nat_lit 1) q63
                let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q70
                have q72 := Tropic.X.NF.mul q16 q3 q12 q13 q68 q69 q71 (@Eq.refl (NSA.Obj.El q2) q13) (Tropic.X.NF.atom q16 q3) (Tropic.X.NF.atom q16 q12) q66
                have q73 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q71 q68
                let q74 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q71 q68
                have q75 := Tropic.X.NF.add q16 q13 q3 q14 q71 q68 q74 rfl q72 (Tropic.X.NF.atom q16 q3) q73
                let q76 := Tropic.Op.inv q16 q23
                let q77 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q76 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q78 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q77
                have q79 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q7 _ _ _ 1 q78
                have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                have q81 := Tropic.X.NF.mul _ q7 _ q8 _ _ _ (Tropic.Op.divRow q16 q7 q23) (Tropic.X.NF.atom q16 q7) (Tropic.X.NF.atom q16 q76) q80
                let q82 := Q 502000000
                have q83 := Tropic.Op.scaleMul q16 2 q82 q6 1 2 rfl (Tropic.Op.castRow q16 2)
                let q84 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q82 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q85 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q84
                have q86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q85 rfl
                let q87 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q84
                let q88 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q84
                have q89 := Tropic.X.NF.scale q16 q82 q6 q87 q88 0 2 1 0 rfl q83 (Tropic.X.NF.atom q16 q82) q86
                let q90 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q7 (nat_lit 1) q77
                have q91 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q90
                have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q82 _ _ _ 1 q91
                have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q92 (@Eq.refl Bool true)
                let q94 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q82 (nat_lit 1) q90
                let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q94
                have q96 := Tropic.X.NF.mul q16 q6 q8 q9 q88 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q90) q95 (@Eq.refl (NSA.Obj.El q2) q9) q89 q81 q93
                let q97 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                let q98 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q97
                have q99 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q98 q95
                have q100 := Tropic.X.NF.add q16 q4 q9 q10 q98 q95 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q95 q98) (@Eq.refl (NSA.Obj.El q2) q10) (Tropic.X.NF.atom q16 q4) q96 q99
                have q101 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                have q102 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q74
                have q103 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q104 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q68
                have q105 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q103 q104
                have q106 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q105 q73
                have q107 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q101 q106 q102
                have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q14 q10) q75 q100 q107
                let q109 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q61 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q110 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q109
                have q111 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q76 _ _ _ 1 q110
                have q112 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q7 _ _ _ 1 q111
                have q113 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q82 _ _ _ 1 q112
                have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q113 rfl
                have q115 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q12 _ _ _ 1 q110
                have q116 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 q63 q109 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 (nat_lit 1) q109) 1 q115
                have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 (@Eq.refl Bool true)
                have q118 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q3 _ _ _ 1 q110
                have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
                have q120 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q4 _ _ _ 1 q110
                have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 (@Eq.refl Bool true)
                let q122 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 (nat_lit 1) q109
                let q123 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q122
                let q124 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q4 (nat_lit 1) q109
                let q125 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q124
                have q126 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q123 q125
                have q127 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q119 q121 q126
                let q128 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 (nat_lit 1) q109)
                let q129 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q128
                let q130 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q125 q123
                have q131 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q130
                have q132 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q117 q127 q131
                let q133 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q82 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q7 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q76
                  (nat_lit 1) q109))
                let q134 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q133
                have q135 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q130)
                have q136 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q114 q132 q135
                have q137 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q108 (Tropic.X.NF.atom q16 q61) q136
                let q140 := Tropic.Op.sub q16 q13 q10
                let q150 := Tropic.Op.mul q16 q140 q61
                have q151 := Iff.mpr (Tropic.Step.inv_good q16 q3 q61 rfl true false) (@And.left _ _ (@cost _))
                have q153 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q113 rfl
                have q154 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
                let q155 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q133
                let q156 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q124
                have q157 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q155 q156
                have q158 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q153 q154 q157
                have q159 := Tropic.X.NF.mul _ q10 _ q11 _ _ _ (Tropic.Op.divRow q16 q10 q3) q100 (Tropic.X.NF.atom q16 q61) q158
                have q160 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q161 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69
                have q162 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69 q125 q156 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q69 q160 q161
                have q163 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q133 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                have q164 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69 q125) q134 q156 q155 q69 (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16)) q69 q162 q163 q161
                have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q12 q11) (Tropic.X.NF.atom q16 q12) q159 q164
                have q166 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q12 q11)) (Tropic.Op.leSub q16 q12 q11) (@And.left _ _ (@Cash.NSARules.hyper_floor q11))
                have q167 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q168 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q168 q160 q167
                have q170 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q169 q163 q167
                have q171 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q150 _ _ _ q165 q166) q170
                have q172 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
                have q173 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q109
                have q174 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 q109 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q109 1 q173
                have q175 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q3 q109 q63 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q12 (nat_lit 1) q109) 1 q174
                have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 (@Eq.refl Bool true)
                let q177 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q63
                have q178 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q129
                have q179 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q172 q176 q178
                let q180 := Tropic.Op.mul q16 q3 q61
                let q181 := Tropic.Op.sub q16 q180 q24
                let q182 := Tropic.Op.mul q16 q181 q69
                have q183 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q184 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q123
                let q185 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                let q186 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q187 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q123 q186 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q123 q183 q184
                have q188 := Tropic.X.NF.mul _ q3 _ q180 _ _ _ rfl (Tropic.X.NF.atom q16 q3) (Tropic.X.NF.atom q16 q61) q119
                have q189 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q180 q24) q188 (Tropic.X.NF.one q16) q187
                have q190 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q182) q189 (@Eq.refl (NSA.Obj.El q2) q69) q179
                have q193 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q194 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q195 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q128
                have q196 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q177 q195 q69 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q193 q194 q167
                have q197 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q156
                have q198 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q156 q69 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q156 q194 q197
                have q199 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q156
                let q200 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q156
                have q201 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q69 q200 q156 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q156) q198 q199
                have q202 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q156) q155
                have q203 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q201 q202
                have q205 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q71
                have q206 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q71
                have q207 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q103 q206
                have q208 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q101 q207 q205
                have q209 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q13 q10) q72 q100 q208
                have q210 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q125
                have q211 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q71 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q97) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16)
                  (⟨1, 0, 0⟩) q109) q129 q125 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q125) q117 q121 q210
                have q212 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q134 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q125)
                have q213 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q114 q211 q212
                have q214 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q150) q209 (Tropic.X.NF.atom q16 q61) q213
                have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q216 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q217 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q156 q129 q125 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q215 q216 q167
                have q218 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q133 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                have q219 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q195 q156) q155 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q125) q134
                  (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q217 q218 q167
                have q225 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q226 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q70
                have q230 := fun (q228 : ¬Tropic.Good q16 true false q4) => @Iff.mp (0 < Q 2000) (¬Tropic.Good q16 true true (Q 2000)) (Tropic.Op.ltNot q16 q17 (Q 2000)) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                  (@Tropic.Step.inv_good q16 _ q4 rfl _ _) (@Tropic.Step.sign_cover q16 q4 q228))
                have q231 := Tropic.X.D.good _ _ q140 _ _ q98 (Tropic.X.NF.atom q16 q4) (Classical.byContradiction q230)
                have q234 := fun (q232 : ¬Tropic.Good q16 true false q82) => @Iff.mp (0 < q82) (¬Tropic.Good q16 true true q82) (Tropic.Op.ltNot q16 q17 q82) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q232)
                have q235 := Tropic.X.D.good q16 true q6 false q82 q87 (Tropic.X.NF.atom q16 q82) (Classical.byContradiction q234)
                have q236 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q235 q86) q89
                have q239 := fun (q237 : ¬Tropic.Good q16 true false q76) => @Iff.mp (0 < q23) (¬Tropic.Good q16 true true q23) (Tropic.Op.ltNot q16 q17 q23) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                  (@Tropic.Step.inv_good q16 q23 q76 rfl _ _) (@Tropic.Step.sign_cover q16 q76 q237))
                have q240 := Tropic.Step.prod_sign q16 q7 q76 q8 (Tropic.Op.divRow q16 q7 q23) false false (Cash.NSARules.nat_nonneg n) (Classical.byContradiction q239)
                have q241 := Tropic.Step.prod_sign q16 q6 q8 q9 rfl false false q236 q240
                have q242 := Tropic.X.D.plus _ _ _ _ _ _ q231 (Tropic.X.D.good _ _ q140 false _ q95 q96 q241) q99
                have q243 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q226 q98
                have q244 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q95 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q226 q98)
                have q245 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q243 q244
                have q246 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q94 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                have q247 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q248 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q249 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q226 q98 q71 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q97) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                  (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q247 q248 q167
                have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q246 q249 q167
                have q252 := fun (q139 : ¬Tropic.Good q16 true true q140) => have q144 := (fun (q143 : Tropic.Good q16 false false q140) => q139 (Tropic.Step.of_zero _ _ true q143) :); have q149 := (fun
                  (q148 : ¬Tropic.Good q16 true false q140) => q139 (Tropic.Step.sign_cover _ _ q148) :); have q152 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q150) _ _ (Classical.byContradiction q149) q151 :);
                  have q221 := (fun (q142 : ¬Tropic.Good q16 false false q3) => have q147 := (fun (q145 : Tropic.Good q16 false false q61) => q142 (@Iff.mp _ _ (Tropic.Step.inv_good q16 q3 q61 rfl false false) q145) :);
                  have q191 := (Tropic.Step.of_zero _ q182 true (Tropic.X.clearEq _ _ q61 q69 rfl q142) :); have q192 := (Tropic.X.D.good q16 true q150 true q182 (@Cash.Proof.node (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16) q129 q177) q190 q191 :); have q204 := (Tropic.X.D.plus _ _ _ _ _ _ q171 (Tropic.X.D.negate _ _ _ _ _ q192 q196) q203 :); have q220 := (Tropic.Step.sign_zero _ _ q152
                  (Tropic.X.D.doneNeg _ _ _ _ _ q204 q214 q219) :); (Tropic.Step.prod_nz _ _ _ _ rfl q144 q147 q220 :) :); have q222 := (Tropic.Step.prod_left q16 q3 q12 q13 rfl (Classical.byContradiction q221) :); have q224 := (fun
                  (q141 : Tropic.Promo q16 true q140 q13) => Tropic.Step.promo_sign _ _ _ _ q141 (Tropic.Step.of_zero q16 q13 true q222) :); have q227 := (Tropic.X.D.negate q16 true q140 q71 q226
                  (Tropic.X.D.lack q16 q140 true q13 q71 q72 q224) q225 :); have q251 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q227 q242 q245) q209 q250 :); (q139 q251 :)
                have q253 := @Iff.mpr _ (Tropic.Good q16 true true q140) (Tropic.Op.leSub q16 q13 q10) (Classical.byContradiction q252)
                let q257 := q12 + 1
                let q258 := Tropic.Op.sub q16 q257 q11
                have q260 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q261 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q125 q123 q156 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q122) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                  (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q160 q260 q167
                have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q193 q261 q167
                have q263 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q262 q163 q167
                let q264 := Tropic.Op.mul q16 q181 q186
                have q265 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q265 rfl
                have q267 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q122
                have q268 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 (@Eq.refl Bool true)
                have q269 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q123
                have q270 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q123 q186 q185 q123 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q123) q266 q268 q269
                have q271 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q264) q189 (@Eq.refl (NSA.Obj.El q2) q186) q270
                have q276 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q185
                have q277 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q123
                have q278 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q129) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q123)
                have q279 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q276 q277 q278
                have q280 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185
                have q281 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q215 q280
                have q282 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q200
                have q283 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q177 q156
                have q284 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q285 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q156
                have q286 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q156 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q122) q123 (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16)) q156 q284 q285
                have q287 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q286 q283
                have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q281 q287 q282
                have q289 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q200) q155
                have q290 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q288 q289
                have q292 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69 q186
                have q293 := Tropic.X.NF.add _ q12 q24 q257 _ _ _ (@Eq.refl (NSA.Obj.El q2) q257) (Tropic.X.NF.atom q16 q12) (Tropic.X.NF.one q16) q292
                have q294 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q186 q69
                have q295 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q186 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69 q125) q156 q69 (@Cash.Proof.node (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16) q186 q69) q162 q294
                have q296 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q186 q69)
                have q297 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q295 q163 q296
                have q298 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q257 q11) q293 q159 q297
                have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q194 q216 q167
                have q300 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q200 q186 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q69 q125) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q183 q299 q167
                have q301 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q300 q218 q167
                have q308 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q309 := pool.val
                let q310 := q309 * q31
                have q311 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q36
                have q312 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q309 _ _ _ 1 q311
                have q313 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q312 rfl
                let q314 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q309 (nat_lit 1) q36
                let q315 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q314
                have q316 := Tropic.X.NF.mul q16 q309 q31 q310 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q309 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16)))) q37 q315 (@Eq.refl (NSA.Obj.El q2) q310) (Tropic.X.NF.atom q16 q309) (Tropic.X.NF.atom q16 q31) q313
                have q317 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q318 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q314) q315 (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16)) q68 q317 q104
                have q319 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q3 q310) (Tropic.X.NF.atom q16 q3) q316 q318
                have q320 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q16 q3 q310) (@val_mul _ _))
                have q321 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q36
                have q322 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q309 _ _ _ 1 q321
                have q323 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 rfl
                let q324 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q26 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                have q325 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q324
                have q326 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q31 _ _ _ 1 q325
                have q327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q326 rfl
                let q328 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q31 (nat_lit 1) q324
                let q329 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q328
                have q330 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q315 q329
                have q331 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q323 q327 q330
                let q332 := Tropic.Op.mul q16 q31 (Tropic.Op.sub q16 q309 q26)
                have q333 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q334 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q309 (nat_lit 1)
                  (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
                have q335 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q333 q334
                have q336 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q309 q26) (Tropic.X.NF.atom q16 q309) (Tropic.X.NF.atom q16 q26) q335
                have q337 := Tropic.X.NF.mul _ q31 _ q332 _ _ _ (@Eq.refl (NSA.Obj.El q2) q332) (Tropic.X.NF.atom q16 q31) q336 q331
                have q338 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q16 q31 _ q332 (@Eq.refl (NSA.Obj.El q2) q332) (@Iff.mp _ _ (@Tropic.Op.eqSub q16 q309 q26) pool_val))
                have q339 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q329 q68
                have q340 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q329 q315 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q314)) q68
                  (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q329 q68) q318 q339
                have q341 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q60 _ _ _ q319 q320) (Tropic.X.D.good _ _ q60 _ _ _ q337 q338) q340
                have q342 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q343 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q329
                have q344 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q329 q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q67) (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q16)) q329 q342 q343
                have q346 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                have q348 := Tropic.X.NF.mul q16 q31 q26 q60 q37 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q324) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q328) (@Eq.refl
                  (NSA.Obj.El q2) q60) (Tropic.X.NF.atom q16 q31) (Tropic.X.NF.atom q16 q26) q347
                have q351 := Iff.mpr (Tropic.Step.inv_good q16 q19 q26 rfl true false) (Cash.NSARules.nat_nonneg (QN 506000000))
                have q352 := Tropic.Step.prod_sign q16 q31 q26 q60 (@Eq.refl (NSA.Obj.El q2) q60) false false (And.left (cost dry)) q351
                let q359 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q19 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))
                let q360 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q359
                have q362 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q364 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩)
                  (⟨1, 0, 0⟩) rfl
                have q365 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q360
                have q366 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (nat_lit 1)
                  (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) q360 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (nat_lit 1)
                  (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q16)) q360 q364 q365
                have q367 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q19 q18) (Tropic.X.NF.atom q16 q19) (Tropic.X.NF.atom q16 q18) q366
                have q368 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q16 q19 q18) (@QN_cast _))
                have q369 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q370 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q18 (nat_lit 1)
                  (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q16))))
                have q371 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q369 q370
                have q375 := fun (q1 : ¬(q13 ≤ q10 ∧ q10 < q14)) => have q255 := (fun (q138 : ¬Tropic.Op.le q16 q14 q10) => have q254 := (And.intro q253 (@Iff.mpr _ _ (@Tropic.Op.ltNot q16 q10 q14) q138) :); (q1 q254 :) :);
                  have q256 := (@Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q14 q10)) (Tropic.Op.leSub q16 q14 q10) (Classical.byContradiction q255) :); have q259 := (Tropic.X.D.good _ _ q258 true _ _ q137
                  (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q256 q151) :); have q304 := (fun (q62 : ¬Tropic.Good q16 false false q3) => have q272 := (Tropic.Step.of_zero _ q264 false (Tropic.X.clearEq _ _ q61 q186 rfl q62) :);
                  have q273 := (Tropic.X.D.good q16 true q258 false q264 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q185 q123) q271 q272 :); have q274 := (Tropic.Step.of_zero _ q182 false
                  (Tropic.X.clearEq _ _ q61 q69 rfl q62) :); have q275 := (Tropic.X.D.good q16 true q258 false q182 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q16) q129 q177) q190 q274 :); have q291 := (Tropic.X.D.plus _ _ _ _ _ _
                  (Tropic.X.D.negate _ _ _ _ _ q259 q263) (Tropic.X.D.plus _ _ _ _ _ _ q275 q273 q279) q290 :); have q302 := (@Iff.mpr _ (Tropic.Good q16 true true q258) (@Tropic.Op.leSub q16 _ q11)
                  (Tropic.X.D.doneNeg _ _ _ _ _ q291 q298 q301) :); (Iff.mp (@Tropic.Op.ltNot q16 q11 _) (@And.right _ _ (@Cash.NSARules.hyper_floor q11)) q302 :) :); have q305 := (Iff.mpr (Tropic.Step.inv_good q16 q3 q61 rfl false false)
                  (Classical.byContradiction q304) :); have q306 := (Iff.mp (Tropic.Step.inv_good q16 q3 q61 rfl true true) (Tropic.Step.of_zero _ _ true q305) :); have q307 := (Tropic.X.D.good _ _ q60 _ _ q68
                  (Tropic.X.NF.atom q16 q3) q306 :); have q345 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q307 q308) q341 q344 :); have q350 := (fun (q59 : ¬Tropic.Good q16 true true q60) => q59
                  (Tropic.X.D.doneNeg _ _ _ _ _ q345 q348 q346) :); have q353 := (Tropic.Step.sign_zero _ _ q352 (Classical.byContradiction q350) :); have q355 := (fun (q27 : ¬Tropic.Good q16 false false q26) =>
                  Tropic.Step.prod_nz q16 q31 q26 q60 (@Eq.refl (NSA.Obj.El q2) q60) q58 q27 q353 :); have q356 := (Iff.mp (Tropic.Step.inv_good q16 q19 q26 rfl false false) (Classical.byContradiction q355) :); have q358 := (fun
                  (q20 : Tropic.Cmp q16 q21 q18 q19) => Tropic.Step.cmp_link _ _ _ _ q20 (Tropic.Step.cmp_z _ _ _ _ q25) q356 :); have q361 := (Tropic.X.D.small q16 true q18 true q19 q360 (Tropic.X.NF.atom q16 q19) q358 :);
                  have q363 := (Tropic.X.D.negate q16 true q18 q360 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q359) q361 q362 :); have q372 := (Tropic.X.D.plus _ _ _ _ _ _ q363
                  (Tropic.X.D.good _ _ q18 _ _ _ q367 q368) q371 :); have q373 := (Tropic.X.D.doneNeg _ _ _ _ _ q372 (Tropic.X.NF.atom q16 q18) q364 :);
                  (@Iff.mp (0 < q18) (¬Tropic.Good q16 true true q18) (Tropic.Op.ltNot q16 q17 q18) (@And.left _ _ (@Q_large _)) q373 :)
                exact Classical.byContradiction q375)

private theorem grid_step (n : ℕˢ) :
    grid n ≤ grid (n+1) ∧
    divisor.val * grid (n+1) =ₐ[accuracy.v] divisor.val * grid n := by
  have k := grid_floor (n+1)
  rw [show ((n+1:ℕˢ):ℝˢ) = (n:ℝˢ)+1 by (suffices q0 : ∀ (x3 : ℕ), @Eq ℝ (@Nat.cast ℝ _ (@HAdd.hAdd ℕ ℕ ℕ _ x3 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Nat.cast x3 + 1) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q9 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
                                           have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                             have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1)
                                             (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n + 1)) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
                                             (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.tr_eq _ _
                                             (hnatCast (n + 1)) _ _ _ q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :);
                                             (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                           exact Transfer.doneClose _ _ q18); clear n k; intro n); simp,
    add_div,mul_add] at k
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := grid (n + 1)
   let q3 := fixed ℝ
   let q4 := divisor.val
   let q5 : (Hy ℝ) := hintCast q2
   let q6 := q4 * q5
   let q7 : (Hy ℝ) := hintCast (grid n)
   let q8 := q4 * q7
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := q6 - q8
   let q14 := Q 2000
   let q15 := q14⁻¹
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 := 2 * catchMax
   let q18 : (Hy ℝ) := hnatCast n
   let q19 := q15 + q17 * (q18 / δ)
   let q20 := Tropic.Op.sub q11 q8 q19
   let q22 := Tropic.Op.sub q11 q7 q5
   let q23 := Tropic.Op.mul q11 q22 q4
   let q25 := Tropic.Step.one q11
   have q26 := Tropic.X.Map.weak q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (grid n) q2
   let q28 := 1 / δ
   let q29 := q17 * q28
   let q30 := Q 502000000
   let q31 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   let q32 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q31
   let q33 := Q 503500000
   let q34 := Tropic.Op.inv q11 q33
   let q35 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q34 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   let q36 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q35
   let q37 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q35)
   have q38 := Tropic.Op.scaleMul q11 2 q30 q17 1 2 rfl (Tropic.Op.castRow q11 2)
   have q39 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q31
   have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
   have q41 := Tropic.X.NF.scale q11 q30 q17 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q31) q32 0 2 1 0 rfl q38 (Tropic.X.NF.atom q11 q30) q40
   have q42 := Tropic.Op.scaleMul _ _ _ q28 _ _ (Tropic.Op.divRow q11 q25 q33) (Tropic.Op.oneRow q11)
   have q43 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q35
   have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Tropic.X.NF.scale q11 q34 q28 q36 q36 0 1 0 0 rfl q42 (Tropic.X.NF.atom q11 q34) q44
   have q46 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q30 _ _ _ 1 q43
   have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 rfl
   have q48 := Tropic.X.NF.mul q11 q17 q28 q29 q32 q36 q37 (@Eq.refl (NSA.Obj.El q3) q29) q41 q45 q47
   let q50 := Tropic.Step.zero q11
   have q52 := fun (q49 : ¬Tropic.Good q11 true false q30) => @Iff.mp (0 < q30) (¬Tropic.Good q11 true true q30) (Tropic.Op.ltNot q11 q50 q30) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q49)
   have q53 := Tropic.X.D.good q11 true q17 false q30 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q11 q30) (Classical.byContradiction q52)
   have q54 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q53 q40) q41
   have q57 := fun (q55 : ¬Tropic.Good q11 true false q34) => @Iff.mp (0 < q33) (¬Tropic.Good q11 true true q33) (Tropic.Op.ltNot q11 q50 q33) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q33 q34 rfl _ _)
     (@Tropic.Step.sign_cover q11 q34 q55))
   have q58 := Tropic.X.D.good _ _ q28 _ _ _ (Tropic.X.NF.atom q11 q34) (Classical.byContradiction q57)
   have q59 := Tropic.Step.prod_sign q11 q17 q28 q29 rfl false false q54 (Tropic.X.D.donePos _ _ _ _ q58 q45)
   let q60 := q6 + q4
   let q61 := q17 * (q18 / δ)
   let q62 := Tropic.Op.sub q11 q60 (q15 + (q61 + q29))
   let q63 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   let q64 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q63
   let q65 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q7 (nat_lit 1) q63
   have q66 := @Cash.Proof.epsR (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q63
   have q67 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q7 _ _ _ 1 q66
   have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q69 := Tropic.X.NF.mul q11 q4 q7 q8 q64 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) (@Eq.refl (NSA.Obj.El q3) q8) (Tropic.X.NF.atom q11 q4) (Tropic.X.NF.atom q11 q7) q68
   let q70 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q18 (nat_lit 1) q35
   let q71 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q70)
   have q72 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q18 _ _ _ 1 q43
   have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := Tropic.X.NF.mul _ q18 _ (q18 / δ) _ _ _ (Tropic.Op.divRow q11 q18 q33) (Tropic.X.NF.atom q11 q18) (Tropic.X.NF.atom q11 q34) q73
   have q75 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q70
   have q76 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q30 _ _ _ 1 q75
   have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q76 rfl
   have q78 := Tropic.X.NF.mul q11 q17 (q18 / δ) q61 q32 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q70) q71 (@Eq.refl (NSA.Obj.El q3) q61) q41 q74 q77
   let q79 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q80 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q79 q71
   have q81 := Tropic.X.NF.add q11 q15 q61 q19 q79 q71 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79) (@Eq.refl (NSA.Obj.El q3) q19) (Tropic.X.NF.atom q11 q15) q78 q80
   have q82 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   have q84 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q70) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q84 q82 q83
   have q86 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)
   have q87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q86
   have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q8 q19) q69 q81 q87
   have q89 := @Iff.mp _ (Tropic.Good q11 true true q20) (Tropic.Op.leSub q11 q8 q19) (@And.left _ _ (@grid_floor n))
   have q90 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q90 q85 q83
   have q92 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q62 _ _ _ q88 q89) q91
   have q93 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q95 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q93 q94
   have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q7 q5) (Tropic.X.NF.atom q11 q7) (Tropic.X.NF.atom q11 q5) q95
   have q97 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q99 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q98
   have q100 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11))))
   have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q99 q100
   have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q22 q25) q96 (Tropic.X.NF.one q11) q101
   have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 rfl
   have q104 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q5 _ _ _ 1 q66
   have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   have q106 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q63) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63))
   have q107 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q103 q105 q106
   have q108 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q63)) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)
   have q109 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q107 q68 q108
   have q110 := Tropic.X.NF.mul _ q4 _ (Tropic.Op.mul q11 q4 (Tropic.Op.sub q11 q22 q25)) _ _ _ rfl (Tropic.X.NF.atom q11 q4) q102 q109
   have q111 := Tropic.X.Map.gap q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (grid n) q2 rfl
   have q113 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q63)
   have q115 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)) (@Cash.Proof.node
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q63))
   have q116 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q114 q115
   have q117 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11)
     (⟨0, 1, 0⟩) q63)))
   have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q113 q116 q117
   have q120 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11)
     (⟨0, 1, 0⟩) q63)))
   have q122 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q35) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q123 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q64
   have q124 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q123
   let q125 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)
   have q126 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q125 q64
   have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q124 q126
   have q128 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q125 q64)
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q122 q127 q128
   have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q131 := Tropic.X.NF.mul q11 q4 q5 q6 q64 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) q125 (@Eq.refl (NSA.Obj.El q3) q6) (Tropic.X.NF.atom q11 q4) (Tropic.X.NF.atom q11 q5) q130
   have q132 := Tropic.X.NF.add q11 q6 q4 q60 q125 q64 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q125 q64) (@Eq.refl (NSA.Obj.El q3) q60) q131 (Tropic.X.NF.atom q11 q4) q126
   have q133 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q37
   have q134 := Tropic.X.NF.add q11 q61 q29 (q61 + q29) q71 q37 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 q71) rfl q78 q48 q133
   have q135 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q71 q79)
   have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q80 q135
   have q137 := Tropic.X.NF.add q11 q15 (q61 + q29) (q15 + (q61 + q29)) q79 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 q71) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 (@Cash.Proof.node (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q71 q79)) (@Eq.refl (NSA.Obj.El q3) (q15 + (q61 + q29))) (Tropic.X.NF.atom q11 q15) q134 q136
   have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q60 (q15 + (q61 + q29))) q132 q137 q129
   have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q70) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q142 q141 q83
   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q143 q140 q83
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q139 q144 q83
   have q146 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q35) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q146 q145 q83
   have q150 := fun (q27 : ¬Tropic.Good q11 true true q22) => have q112 := (Tropic.Step.prod_sign q11 q4 (Tropic.Op.sub q11 q22 q25) (Tropic.Op.mul q11 q4 (Tropic.Op.sub q11 q22 q25)) rfl false false (@And.left _ _ (@cost _))
     (Tropic.X.Gap.pos _ _ q111 q27) :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ q92 (Tropic.X.D.good _ _ q62 false _ _ q110 q112) q118 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.good _ _ q62 false _ q37 q48 q59) q119 q120 :); have q148 := (@Iff.mpr _ (Tropic.Good q11 true true q62) (@Tropic.Op.leSub q11 _ _) (Tropic.X.D.doneNeg _ _ _ _ _ q121 q138 q147) :);
     (Iff.mp (@Tropic.Op.ltNot q11 _ _) (@And.right _ _ k) q148 :)
   have q151 := @Iff.mpr _ (Tropic.Good q11 true true q22) q26 (Classical.byContradiction q150)
   have q154 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
   let q155 := Q 507000000
   have q156 := @Iff.mp _ (¬Tropic.Cmp q11 q155 (Q 509000000) q25) (@Iff.refl _) (Q_gap q154)
   have q157 := Tropic.Step.cmp_link q11 (Scale.v (QS 509000000)) (Q 509000000) q25 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q156)
   have q158 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q63
   have q159 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q7 _ _ _ 1 q158
   have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
   have q161 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q5 _ _ _ 1 q158
   have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q161 rfl
   have q163 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63)) (@Cash.Proof.leaf
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)
   have q164 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q162 q160 q163
   have q165 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q96 (Tropic.X.NF.atom q11 q4) q164
   have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q90 q139 q83
   have q168 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q125
   have q169 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q113 q168
   have q170 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q6 q8) q131 q69 q169
   have q175 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503000000 rfl
   have q176 := @Iff.mp _ (¬Tropic.Cmp q11 q30 (Q 503000000) q25) (@Iff.refl _) (Q_gap q175)
   let q177 := Tropic.Step.cost q11 (Scale.v (QS 503000000))
   let q178 := Q 506000000
   let q179 := pool.val
   let q180 := dry.val
   let q181 := q179 * q180
   let q182 := K ^ 2
   let q183 := Tropic.Op.mul q11 q180 q182
   let q184 := Tropic.Op.mul q11 q179 q178
   have q185 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 3 (Q 503000000) 33 rfl rfl
   have q186 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 4 (Tropic.Step.cost q11
     (Q 503000000)) 33 rfl rfl
   let q187 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q30) (Q 503000000)
   have q188 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q187)
   have q189 := Tropic.Mag.weak _ _ _ q12 _ _ q185 _ _ q186 (Tropic.Step.cost_lb q11 (Q 503000000)) (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.leftMark _ _ _ _ q188)
   have q190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ _ _ _ (@Tropic.spot_intro q11 _ 4 _ 33 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ (@Tropic.Mag.rootMark q11 _))) _ q189
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 1 q25 33 rfl rfl))) _ q190
   have q192 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 1 q25 33 rfl rfl
   have q193 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Q 503000000) q25) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q194 := Tropic.checked q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                        (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                        (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12
     (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20) (Tropic.fork q11 19
     (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q185 q193 q157 _ q191 q194
   have q196 := Tropic.Mag.joinOut _ _ _ _ q195 (@Tropic.Mag.forceOut q11 _ q187 q30 q25 _ q192 _ _ q185 q176 q157 _ q191 q194)
   have q198 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
   have q199 := @Iff.mp _ (¬Tropic.Cmp q11 q14 q30 q25) (@Iff.refl _) (Q_gap q198)
   have q200 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 19 q30 33 rfl rfl
   have q201 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 20 (Tropic.Step.cost q11 q30) 33 rfl rfl
   have q202 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 q14 q30)
   have q203 := Tropic.Mag.weak _ _ _ q12 _ _ q200 _ _ q201 (Tropic.Step.cost_lb q11 q30) (Tropic.Step.cmp_z _ _ _ _ q199) q202
   have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ _ q30 _ (@Tropic.spot_intro q11 _ 20 _ 33 rfl rfl) (@Tropic.Mag.rightMark q11 _ q14 q30 (@Tropic.Mag.rootMark q11 _))) _ q203
   have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ q192)) _ q204
   have q206 := Tropic.checked q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                        (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                        (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12
     (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20) (Tropic.fork q11 19
     (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))))) 33 rfl rfl
   have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q200 q199 q157 _ q205 q206
   have q210 := fun (q208 : Tropic.Good q11 false false q177) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q208)
   have q217 := fun (q197 : Tropic.Cmp q11 q12 q177 q25) => have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q177 33 rfl rfl) _ _ q192 q197 q210 q202 :); have q212 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q192))) _ q211 :); have q213 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q177 33 rfl rfl) _ q212
     (@Tropic.checked q11 _ _ 33 rfl rfl) :); have q214 := (Tropic.Mag.weak _ _ _ _ _ _ q185 _ _ q192 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q176) q213 :);
     have q215 := (Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q185 q176 q157 _ q214 (@Tropic.checked q11 _ _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q215) :)
   have q218 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 0 q177 33 rfl rfl
   have q219 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 2 (Scale.v (QS 503000000)) 33 rfl rfl
   have q220 := Tropic.Mag.weak _ _ _ q12 _ _ q218 _ _ q219 (Tropic.Step.cost_ub _ _ q217) q210 (Tropic.Mag.leftMark _ _ _ _ q188)
   have q221 := Tropic.Mag.plus _ _ _ _ q220 _ (@Tropic.Mag.weak q11 _ q187 _ _ _ q219 q25 _ q192 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q11 q12 q177 _ (Tropic.Step.cost_ub _ _ q217) q210) (@Tropic.Mag.rightMark q11 q187 _ _
     (Tropic.Mag.rootMark q11 q187)))
   have q222 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q187 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q192))) _ q221
   have q223 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q177 33 rfl rfl) _ q222 (@Tropic.checked q11 _ _ 33 rfl rfl)
   have q226 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
   have q227 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 503000000) q33 q25) (@Iff.refl _) (Q_gap q226)
   have q228 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 5 q33 33 rfl rfl
   have q229 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 21 q34 33 rfl rfl
   have q230 := Tropic.Mag.ofInv _ _ _ _ q228 _ _ q229 (@Eq.refl (NSA.Obj.El q3) q34) (Tropic.Step.cmp_z _ _ _ _ q227)
   have q231 := Tropic.Mag.ofUnit _ _ q187 _ (Tropic.Mag.negUnit _ _ _ q230)
   have q234 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q236 := fun (q232 : ¬Tropic.Cmp q11 q12 q30 q17) => have q233 := (Tropic.X.D.small q11 false q30 false q17 q32 q41 q232 :); have q235 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q233 q234)
     (Tropic.X.NF.atom q11 q30) :); (Tropic.Step.cmp_z _ _ _ _ q199 q235 :)
   have q237 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q236) (Tropic.Step.cmp_z _ _ _ _ q199)
   have q242 := fun (q238 : ¬Tropic.Cmp q11 q12 q34 q28) => have q239 := (Tropic.X.D.small q11 false q34 false q28 q36 q45 q238 :); have q240 := (Tropic.X.D.donePos _ _ _ _ q239 (Tropic.X.NF.atom q11 q34) :); have q241 := (Iff.mp
     (Tropic.Step.inv_good q11 q33 q34 rfl false false) q240 :); (Tropic.Step.cmp_z _ _ _ _ q227 q241 :)
   have q245 := fun (q243 : Tropic.Good q11 false false q34) => Tropic.Step.cmp_z _ _ _ _ q227 (@Iff.mp _ _ (Tropic.Step.inv_good q11 q33 q34 rfl false false) q243)
   have q246 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) q245
   have q247 := Tropic.Step.prod_nz q11 q17 q28 q29 rfl q237 q246
   have q248 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 22 q17 33 rfl rfl
   have q249 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 23 q28 33 rfl rfl
   have q250 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 24 q29 33 rfl rfl
   have q251 := Tropic.Mag.ofMul _ _ _ _ q248 _ _ q249 _ _ q250 (@Eq.refl (NSA.Obj.El q3) q29) q247
   have q252 := Tropic.Mag.plus _ _ _ _ q231 _ (Tropic.Mag.ofUnit _ _ q187 _ q251)
   have q257 := fun (q253 : ¬Tropic.Cmp q11 q12 q17 q30) => have q254 := (Tropic.X.D.small q11 false q17 false q30 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q11 q30) q253 :);
     have q255 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q254 q40) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q236) (Tropic.Step.cmp_z _ _ _ _ q199) q255 :)
   have q258 := Tropic.Mag.weak _ _ _ _ _ _ q248 _ _ q200 (Classical.byContradiction q257) q237 (Tropic.Mag.leftMark _ _ _ _ q188)
   have q262 := fun (q259 : ¬Tropic.Cmp q11 q12 q28 q34) => have q260 := (Tropic.X.D.small _ false _ false _ _ (Tropic.X.NF.atom q11 q34) q259 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) q245 (Tropic.X.D.donePos _ _ _ _ q260 q45) :)
   have q263 := Tropic.Mag.weak _ _ _ _ _ _ q249 _ _ q229 (Classical.byContradiction q262) q246 (Tropic.Mag.leftMark _ _ _ _ q188)
   have q267 := Tropic.checked q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                        (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                        (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12
     (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20) (Tropic.fork q11 19
     (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))))))) 33 rfl rfl
   have q272 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q125
   have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q272
   have q274 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q122 q273 q168
   have q275 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q6 (q15 + (q61 + q29))) q131 q137 q274
   have q276 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q6 (q15 + (q61 + q29)))) (@Tropic.Op.leSub q11 q6 _) (@And.left _ _ k)
   have q277 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q278 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q277 q85 q83
   have q279 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q122 q278 q83
   have q280 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q275 q276) q279
   have q281 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)
   have q282 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63))
   have q283 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q143 q282
   have q284 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q37 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)) (@Cash.Proof.leaf
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63))
   have q285 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q281 q283 q284
   have q287 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65)
   have q288 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q122 q287
   have q289 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q5 (nat_lit 1) q63))
   have q290 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q288 q289
   have q293 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q113 q277 q83
   have q295 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q3) q23) _ false (Classical.byContradiction q150) (And.left (cost (pool * dry)))
   have q303 := fun (q299 : Tropic.Good q11 false false q14) => have q300 := (Iff.mpr (Tropic.Step.inv_good q11 q14 q15 rfl false false) q299 :); have q301 := (Iff.mp (Tropic.Step.inv_good q11 q14 q15 rfl true true)
     (Tropic.Step.of_zero q11 q15 true q300) :); (@Iff.mp (0 < q14) (¬Tropic.Good q11 true true q14) (Tropic.Op.ltNot q11 q50 q14) (@And.left _ _ (@Q_large _)) q301 :)
   let q304 := Tropic.Op.mul q11 q33 q14
   have q305 := Tropic.Step.prod_nz q11 q33 q14 q304 rfl (Tropic.Step.cmp_z _ _ _ _ q227) q303
   let q307 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 (Q 503000000)) q33) q178
   have q308 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q307)
   have q309 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)
   have q310 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q186 q309) _ (@Tropic.Mag.weak q11 _ q307 q12 _ _ q185 _ _ q186 (Tropic.Step.cost_lb q11 (Q 503000000)) (Tropic.Step.cmp_z _ _ _ _ q176)
     (@Tropic.Mag.leftMark q11 q307 q12 _ (Tropic.Mag.leftMark _ _ _ _ q308)))
   have q311 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ q192)) _ q310
   have q312 := Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q185 q193 q157 _ q311 q194
   have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q307 _ (@Tropic.Mag.ofOne q11 _ _ q192)) _ (@Tropic.Mag.plus q11 _ q307 _ (@Tropic.Mag.marked q11 _ q307 q33 _ (@Tropic.spot_intro q11 _ 6 _ 33 rfl rfl)
     (@Tropic.Mag.rightMark q11 q307 _ q33 q308)) _ (@Tropic.Mag.weak q11 _ q307 q12 q33 _ q228 _ _ (@Tropic.spot_intro q11 _ 6 _ 33 rfl rfl) (@Tropic.Step.cost_lb q11 q33) (Tropic.Step.cmp_z _ _ _ _ q227)
     (@Tropic.Mag.leftMark q11 q307 q12 _ (Tropic.Mag.leftMark _ _ _ _ q308))))
   have q314 := Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q228 q227 q157 _ q313 (@Tropic.checked q11 _ _ 33 rfl rfl)
   have q315 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
   have q316 := @Iff.mp _ (¬Tropic.Cmp q11 q33 q178 q25) (@Iff.refl _) (Q_gap q315)
   have q317 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)
   have q318 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 7 q178 33 rfl rfl
   have q319 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 8 (Tropic.Step.cost q11 q178) 33 rfl rfl
   have q320 := Tropic.Mag.weak _ _ _ q12 _ _ q318 _ _ q319 (Tropic.Step.cost_lb q11 q178) (Tropic.Step.cmp_z _ _ _ _ q316) q317
   have q321 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ q307 q178 _ (@Tropic.spot_intro q11 _ 8 _ 33 rfl rfl) (@Tropic.Mag.rightMark q11 q307 _ q178 (Tropic.Mag.rootMark q11 q307))) _ q320
   have q322 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q307 _ (@Tropic.Mag.ofOne q11 _ _ q192)) _ q321
   have q323 := Tropic.checked q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                        (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                        (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12
     (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20) (Tropic.fork q11 19
     (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))) 33 rfl rfl
   have q324 := Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q318 q316 q157 _ q322 q323
   have q325 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q312 q314) q324
   have q326 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q307 q12 q177 _ q218 _ _ q219 (Tropic.Step.cost_ub _ _ q217) q210 q317) _ (@Tropic.Mag.weak q11 _ q307 _ _ _ q219 q25 _ q192 (@And.left _ _ (@QS_cmp _))
     (@Tropic.Step.cmp_link q11 q12 q177 _ (Tropic.Step.cost_ub _ _ q217) q210) q309)
   have q327 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q307 _ (@Tropic.Mag.negUnit q11 _ _ (@Tropic.Mag.ofOne q11 _ _ q192))) _ q326
   have q328 := Tropic.Mag.forceMark _ _ _ _ _ q218 _ q327 (@Tropic.checked q11 _ _ 33 rfl rfl)
   have q337 := fun (q335 : ¬Tropic.Good q11 true false q15) => @Iff.mp (0 < q14) (¬Tropic.Good q11 true true q14) (Tropic.Op.ltNot q11 q50 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q11 q14 q15 rfl true true)
     (@Tropic.Step.sign_cover q11 q15 q335))
   have q338 := Iff.mp (Tropic.Step.inv_good q11 q14 q15 rfl true false) (Classical.byContradiction q337)
   have q339 := Tropic.Step.prod_sign _ _ _ q304 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q33 q34 (@Eq.refl (NSA.Obj.El q3) q34) _ _) (Classical.byContradiction q57)) q338
   let q340 := Tropic.Op.mul q11 q4 q304
   have q341 := Tropic.Step.prod_sign _ q4 _ q340 rfl false false (And.left (cost (pool * dry))) q339
   let q342 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   let q343 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q342)
   have q344 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q342
   have q345 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q179 _ _ _ 1 q344
   have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q345 rfl
   have q347 := Tropic.X.NF.mul q11 q179 q180 q181 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q342) q343 (@Eq.refl (NSA.Obj.El q3) q181) (Tropic.X.NF.atom q11 q179) (Tropic.X.NF.atom q11 q180) q346
   have q349 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q342) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q350 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q342) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q351 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q350 q123
   have q352 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q4 q181) (Tropic.X.NF.atom q11 q4) q347 q351
   have q353 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q4 q181) (@val_mul _ _))
   have q354 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q355 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q350 q354 q83
   have q356 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q352 q353) q355
   have q357 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q63)
   have q358 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q350 q357
   have q365 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 11 q179 33 rfl rfl
   have q366 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 12 q180 33 rfl rfl
   have q367 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 13 q181 33 rfl rfl
   have q371 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
   have q372 := @Iff.mp _ (¬Tropic.Cmp q11 q178 q155 q25) (@Iff.refl _) (Q_gap q371)
   have q373 := Tropic.Step.prod_nz q11 q155 q155 q182 (Tropic.Op.powTwo q11 q155) (Tropic.Step.cmp_z _ _ _ _ q372) (Tropic.Step.cmp_z _ _ _ _ q372)
   have q374 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 9 q155 33 rfl rfl
   have q375 := Tropic.spot_intro q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                           (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                           (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14
     (Tropic.fork q11 12 (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20)
     (Tropic.fork q11 19 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) 14 q182 33 rfl rfl
   have q376 := Tropic.Mag.ofMul _ _ _ _ q374 _ _ q374 _ _ q375 (Tropic.Op.powTwo q11 q155) q373
   have q377 := Tropic.Mag.ofUnit _ _ q307 _ (Tropic.Mag.negUnit _ _ _ q376)
   have q378 := Tropic.Mag.plus _ _ _ _ q377 _ (@Tropic.Mag.plus q11 _ q307 _ (@Tropic.Mag.strong q11 _ q307 q33 q25 _ q192 q178 _ q318 q316 q157) _ (@Tropic.Mag.strong q11 _ q307 q178 q25 _ q192 q155 _ q374 q372 q157))
   have q394 := Tropic.Step.square q11 q155 q182 (Tropic.Op.powTwo q11 q155)
   have q395 := Tropic.Step.prod_sign q11 q180 q182 q183 rfl false false (And.left (cost dry)) q394
   have q397 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q398 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   have q399 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q155 _ _ _ 1 1 q398
   have q400 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q399 rfl
   have q401 := Tropic.X.NF.mul _ q155 q155 q182 _ _ _ (Tropic.Op.powTwo q11 q155) (Tropic.X.NF.atom q11 q155) (Tropic.X.NF.atom q11 q155) q400
   let q402 := q182⁻¹
   have q403 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q404 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q155 _ _ _ 2 q403
   have q405 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q404 (@Eq.refl Bool true)
   have q406 := @Cash.Proof.epsR (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q407 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q180 _ _ _ 1 q406
   have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q407 rfl
   have q409 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q410 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q405 q408 q409
   have q411 := @Eq.refl (NSA.Obj.El q3) (Tropic.Op.mul q11 q182 (Tropic.Op.sub q11 q180 q402))
   have q412 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q413 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q342)
   have q414 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q412 q413
   have q415 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q180 q402) (Tropic.X.NF.atom q11 q180) (Tropic.X.NF.atom q11 q402) q414
   have q416 := Tropic.X.NF.mul _ q182 _ (Tropic.Op.mul q11 q182 (Tropic.Op.sub q11 q180 q402)) _ _ _ q411 q401 q415 q410
   have q417 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q11 q182 _ _ q411 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q180 q402) dry_val))
   have q418 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q419 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q420 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q418 q419 q83
   have q421 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q183 _ _ _ q416 q417) q420
   have q422 := @Eq.refl (NSA.Obj.El q3) (@Tropic.Op.mul q11 (Tropic.Op.sub q11 (Tropic.Op.mul q11 q182 q402) q25) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11))))
   have q423 := Tropic.Op.subRow q11 (Tropic.Op.mul q11 q182 q402) q25
   let q424 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q425 := @Eq.refl (NSA.Obj.El q3) (Tropic.Op.mul q11 q182 q402)
   have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q404 rfl
   have q427 := Tropic.X.NF.mul q11 q182 q402 (Tropic.Op.mul q11 q182 q402) q424 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) q425 q401 (Tropic.X.NF.atom q11 q402) q426
   have q428 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q429 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q428
   have q430 := Tropic.X.NF.sub _ _ _ _ _ _ _ q423 q427 (Tropic.X.NF.one q11) q429
   have q431 := @Eq.refl (NSA.Obj.El q3) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q432 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q398 rfl
   have q433 := @Cash.Proof.epsR (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q434 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q433 (@Eq.refl Bool true)
   have q435 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))))
   have q436 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q432 q434 q435
   have q437 := Tropic.X.NF.mul _ _ _ _ _ _ _ q422 q430 q431 q436
   have q438 := Tropic.X.clearEq q11 q182 q402 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) rfl q373
   have q439 := Tropic.Step.of_zero _ (@Tropic.Op.mul q11 (Tropic.Op.sub q11 (Tropic.Op.mul q11 q182 q402) q25) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) true q438
   have q440 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q402 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q441 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q97 q440 q83
   have q442 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q183 _ _ _ q437 q439) q441
   have q443 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q444 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q440 q443
   have q445 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))))
   have q446 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q444 q445
   have q447 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q448 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q447
   have q450 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q451 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q180 _ _ _ 1 q450
   have q452 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q451 rfl
   have q453 := Tropic.X.NF.mul q11 q180 q182 q183 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q342) q424 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) (@Eq.refl (NSA.Obj.El q3) q183)
     (Tropic.X.NF.atom q11 q180) q401 q452
   have q454 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q180 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q155 (nat_lit 2) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q463 := fun (q461 : ¬Tropic.Good q11 true false q178) => @Iff.mp (0 < q178) (¬Tropic.Good q11 true true q178) (Tropic.Op.ltNot q11 q50 q178) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q461)
   have q464 := Tropic.Step.prod_sign q11 q179 q178 q184 (@Eq.refl (NSA.Obj.El q3) q184) false false (And.left (cost pool)) (Classical.byContradiction q463)
   let q466 : (Hy ℝ) := hnatCast (QN 506000000)
   let q467 : (Hy ℝ) := (hnatCast N)⁻¹
   have q468 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q469 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q466 _ _ _ 1 q468
   have q470 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q469 rfl
   have q471 := @Cash.Proof.epsR (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q472 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q179 _ _ _ 1 q471
   have q473 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q472 (@Eq.refl Bool true)
   have q474 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q475 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q470 q473 q474
   have q476 := @Eq.refl (NSA.Obj.El q3) (Tropic.Op.mul q11 q466 (Tropic.Op.sub q11 q179 q467))
   have q477 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q478 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q479 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q477 q478
   have q480 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q179 q467) (Tropic.X.NF.atom q11 q179) (Tropic.X.NF.atom q11 q467) q479
   have q481 := Tropic.X.NF.mul _ q466 _ (Tropic.Op.mul q11 q466 (Tropic.Op.sub q11 q179 q467)) _ _ _ q476 (Tropic.X.NF.atom q11 q466) q480 q475
   have q482 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q11 q466 _ _ q476 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q179 q467) pool_val))
   have q483 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q484 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q485 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q483 q484 q83
   have q486 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q184 _ _ _ q481 q482) q485
   have q487 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))))
   have q488 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467
     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q489 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q487 q488
   have q491 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))
   have q492 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q179 _ _ _ 1 q491
   have q493 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q492 (@Eq.refl Bool true)
   let q494 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q178 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))
   have q495 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q494
   have q496 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q179 _ _ _ 1 q495
   have q497 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q496 rfl
   have q498 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q179 (nat_lit 1) q494))
   have q499 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q493 q497 q498
   have q500 := @Eq.refl (NSA.Obj.El q3) (Tropic.Op.mul q11 q179 (Tropic.Op.sub q11 q466 q178))
   have q501 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q494 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q502 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q503 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q501 q502
   have q504 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q466 q178) (Tropic.X.NF.atom q11 q466) (Tropic.X.NF.atom q11 q178) q503
   have q505 := Tropic.X.NF.mul _ q179 _ (Tropic.Op.mul q11 q179 (Tropic.Op.sub q11 q466 q178)) _ _ _ q500 (Tropic.X.NF.atom q11 q179) q504 q499
   have q506 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q11 q179 _ _ q500 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q466 q178) (@QN_cast _)))
   let q507 := Tropic.Op.mul q11 q466 q467
   have q508 := @Eq.refl (NSA.Obj.El q3) (@Tropic.Op.mul q11 (Tropic.Op.sub q11 q507 q25) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q509 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q469 rfl
   have q510 := Tropic.X.NF.mul q11 q466 q467 q507 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
     (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))) (@Eq.refl (NSA.Obj.El q3) q507) (Tropic.X.NF.atom q11 q466) (Tropic.X.NF.atom q11 q467) q509
   have q511 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q512 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q511
   have q513 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q507 q25) q510 (Tropic.X.NF.one q11) q512
   have q514 := @Cash.Proof.epsR (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))
   have q515 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q514 (@Eq.refl Bool true)
   have q516 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q432 q515 q487
   have q517 := Tropic.X.NF.mul _ _ _ _ _ _ _ q508 q513 q431 q516
   have q519 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q466 q178) (@QN_cast _))
   have q521 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q522 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q523 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q494)
   have q524 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q522 q523
   have q528 := fun (q518 : ¬Tropic.Cmp q11 q12 q178 q466) => have q520 := (Tropic.X.D.small q11 true q178 true q466 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q466) q518 :); have q525 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q520 q521)
     (Tropic.X.D.good _ _ q178 _ _ _ q504 q519) q524 :); have q526 := (Tropic.X.D.doneNeg _ _ _ _ _ q525 (Tropic.X.NF.atom q11 q178) q501 :);
     (@Iff.mp (0 < q178) (¬Tropic.Good q11 true true q178) (Tropic.Op.ltNot q11 q50 q178) (@And.left _ _ (@Q_large _)) q526 :)
   have q529 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q528) (Tropic.Step.cmp_z _ _ _ _ q316)
   have q530 := Tropic.X.clearEq q11 q466 q467 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) rfl q529
   have q531 := Tropic.Step.of_zero _ (@Tropic.Op.mul q11 (Tropic.Op.sub q11 q507 q25) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) true q530
   have q532 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q533 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q97 q532 q83
   have q534 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q184 _ _ _ q517 q531) q533
   have q535 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q179 (nat_lit 1) q494)) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩)
     (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q467 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11))))))
   have q536 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q184 _ _ _ q505 q506) q534 q535
   have q537 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q466 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q538 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q494))
   have q539 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q537 q538
   have q540 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q494))
   have q541 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q533 q539 q540
   have q542 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q496 rfl
   have q543 := Tropic.X.NF.mul q11 q179 q178 q184 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q494) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179
     (nat_lit 1) q494)) (@Eq.refl (NSA.Obj.El q3) q184) (Tropic.X.NF.atom q11 q179) (Tropic.X.NF.atom q11 q178) q542
   have q544 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q179 (nat_lit 1) q494) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q552 := Tropic.checked q11 ({ base := 33, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q177) (Tropic.fork q11 1 (fun h => q25) fun h => Scale.v (QS 503000000))) (Tropic.fork q11 3
                                        (fun h => Q 503000000) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 (Q 503000000)) fun h => q33))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q33) (Tropic.fork q11 7
                                        (fun h => q178) fun h => Tropic.Step.cost q11 q178)) (Tropic.fork q11 9 (fun h => q155) (Tropic.fork q11 10 (fun h => q13) fun h => q179)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12
     (fun h => q180) (Tropic.fork q11 13 (fun h => q181) fun h => q182)) (Tropic.fork q11 15 (fun h => q183) (Tropic.fork q11 16 (fun h => q184) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => q20) (Tropic.fork q11 19
     (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => q34) fun h => q17) (Tropic.fork q11 23 (fun h => q28) fun h => q29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 18))))))))) 33 rfl rfl
   have q559 := fun (q557 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 (q8 + q4) q19)) => Iff.mp (@Tropic.Op.ltNot q11 q19 _) (@And.right _ _ (@grid_floor n)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 _ q19)
     (@Tropic.Step.sign_cover q11 _ q557))
   have q560 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) q64
   have q561 := Tropic.X.NF.add q11 q8 q4 (q8 + q4) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) q64 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) q64) (@Eq.refl (NSA.Obj.El q3) (q8 + q4)) q69 (Tropic.X.NF.atom q11 q4) q560
   have q562 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q124 q560
   have q563 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 (q8 + q4) q19) q561 q81 q562
   have q564 := Tropic.X.D.good _ _ q20 _ _ _ q563 (Classical.byContradiction q559)
   have q565 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q30 (nat_lit 1) q70)) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11)))))
   have q566 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q140 q565
   have q567 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q65) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q11) q30 (nat_lit 1) q70)) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
     (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q11)))))
   have q568 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q566 q567
   have q572 := fun (q1 : ¬(grid n ≤ q2 ∧ AlmostEq (Scale.v accuracy) q6 q8)) => have q153 := (fun (q24 : ¬Tropic.Cmp q11 (Scale.v (QS 503000000)) q25 q13) => have q152 := (@And.intro _ (AlmostEq (Scale.v accuracy) q6 q8) q151 (@Iff.mpr _ _
     (@Iff.refl _) q24) :); (q1 q152 :) :); have q172 := (fun (q21 : ¬Tropic.Cmp q11 q12 q13 q23) => have q167 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q165 q21) q166 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q153) q157 (Tropic.X.D.donePos _ _ _ _ q167 q170) :) :); have q173 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q157 :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ q192 _ _
     (@Tropic.spot_intro q11 _ 10 q13 33 rfl rfl) (Classical.byContradiction q153) q157 q223 :); have q225 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q187 _ (@Tropic.Mag.ofUnit q11 _ q187 _
     (@Tropic.Mag.ofOne q11 _ _ q192)) 2) _ q224 :); have q270 := (fun (q174 : Tropic.Cmp q11 q12 q13 q29) => have q264 := (Tropic.Mag.plus _ _ _ _ q263 _ (@Tropic.Mag.weak q11 _ q187 q12 q13 _
     (@Tropic.spot_intro q11 _ 10 q13 33 rfl rfl) q29 _ q250 q174 q173 (Tropic.Mag.leftMark _ _ _ _ q188)) :); have q265 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ q187 _ (@Tropic.Mag.marked q11 _ q187 q30 _ q201
     (@Tropic.Mag.rightMark q11 q187 q12 q30 q188)) _ (@Tropic.Mag.weak q11 _ q187 q12 q30 _ q200 _ _ q201 (Tropic.Step.cost_lb q11 q30) (Tropic.Step.cmp_z _ _ _ _ q199) (Tropic.Mag.leftMark _ _ _ _ q188))) _
     (Tropic.Mag.plus _ _ _ _ q258 _ q264) :); have q266 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q225 _ q252) _ q265 :); have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q228 q227 q157 _ q266 q267 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q268) :) :); have q271 := (Tropic.X.D.small q11 true q13 true q29 q37 q48 q270 :); have q297 := (fun (q9 : ¬Tropic.Cmp q11 q12 q13 q20) =>
     have q286 := (Tropic.X.D.plus _ _ _ _ _ _ q280 (Tropic.X.D.small _ true _ false _ _ q88 q9) q285 :); have q291 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q271 q146) q286 q290 :);
     have q292 := (Tropic.X.D.good _ _ q23 _ _ _ q170 (Tropic.X.D.doneNeg _ _ _ _ _ q291 q170 q166) :); have q294 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q292 q293) q165 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q172) q173 (Tropic.Step.sign_zero _ _ q294 q295) :) :); have q298 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q297) q173 :); have q329 := (Tropic.Mag.weak _ _ _ _ _ _ q192 _ _
     (@Tropic.spot_intro q11 _ 10 q13 33 rfl rfl) (Classical.byContradiction q153) q157 q328 :); have q334 := (fun (q331 : Tropic.Good q11 false false q4) => have q332 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl
     (NSA.Obj.El q3) q23) q331 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q172) q173 q332 :) :); have q363 := (fun (q330 : ¬Tropic.Cmp q11 q12 q4 q181) =>
     have q348 := (Tropic.X.D.small q11 true q4 true q181 q343 q347 q330 :); have q359 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q348 q349) q356 q358 :); have q360 := (Tropic.X.D.doneNeg _ _ _ _ _ q359
     (Tropic.X.NF.atom q11 q4) q140 :); have q361 := (Tropic.Step.prod_sign _ _ _ q340 rfl _ false q360 q339 :); (Tropic.Step.prod_nz q11 q4 q304 q340 (@Eq.refl (NSA.Obj.El q3) q340) q334 q305 (Tropic.Step.sign_zero _ _ q341 q361) :) :);
     have q364 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q363) q334 :); have q368 := (Tropic.Mag.ofMul _ _ _ _ q365 _ _ q366 _ _ q367 (@Eq.refl (NSA.Obj.El q3) q181) q364 :); have q369 := (Tropic.Mag.plus _ _ _ _ q329 _
     (Tropic.Mag.ofUnit _ _ q307 _ q368) :); have q370 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 _ q307 _ (@Tropic.Mag.ofUnit q11 _ q307 _ (@Tropic.Mag.ofOne q11 _ _ q192)) 2) _ q369 :); have q382 := (fun
     (q379 : Tropic.Good q11 false false q180) => have q380 := (Tropic.Step.prod_right q11 q179 q180 q181 rfl q379 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q363) q334 q380 :) :);
     have q383 := (Tropic.Step.prod_nz q11 q180 q182 q183 rfl q382 q373 :); have q384 := (Tropic.Mag.ofMul _ _ _ _ q366 _ _ q375 _ _ (@Tropic.spot_intro q11 _ 15 q183 33 rfl rfl) rfl q383 :); have q385 := (Tropic.Mag.ofUnit _ _ q307 _
     (Tropic.Mag.negUnit _ _ _ q384) :); have q389 := (fun (q386 : Tropic.Good q11 false false q179) => have q387 := (Tropic.Step.prod_left q11 q179 q180 q181 rfl q386 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q363) q334 q387 :) :); have q390 := (Tropic.Step.prod_nz q11 q179 q178 q184 rfl q389 (Tropic.Step.cmp_z _ _ _ _ q316) :); have q391 := (Tropic.Mag.ofMul _ _ _ _ q365 _ _ q318 _ _
     (@Tropic.spot_intro q11 _ 16 q184 33 rfl rfl) rfl q390 :); have q392 := (Tropic.Mag.ofUnit _ _ q307 _ (Tropic.Mag.negUnit _ _ _ q391) :); have q457 := (fun (q393 : ¬Tropic.Cmp q11 q12 q183 q25) =>
     have q396 := (Tropic.X.D.small _ true _ true q25 _ (Tropic.X.NF.one q11) q393 :); have q449 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q396 q397) (Tropic.X.D.plus _ _ _ _ _ _ q421 q442 q446) q448 :);
     have q455 := (Tropic.Step.sign_zero _ _ q395 (Tropic.X.D.doneNeg _ _ _ _ _ q449 q453 q454) :); (Tropic.Step.prod_nz q11 q180 q182 q183 (@Eq.refl (NSA.Obj.El q3) q183) q382 q373 q455 :) :); have q458 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q11 _ 15 q183 33 rfl rfl) _ _ q192 (Classical.byContradiction q457) q383 q317 :); have q459 := (Tropic.Mag.plus _ _ _ _ q385 _ (Tropic.Mag.plus _ _ _ _ q392 _ q458) :); have q547 := (fun
     (q460 : ¬Tropic.Cmp q11 q12 q184 q25) => have q465 := (Tropic.X.D.small _ true _ true q25 _ (Tropic.X.NF.one q11) q460 :); have q490 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q465 q397) q486 q489 :);
     have q545 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q490 q536 q541) q543 q544 :); (Tropic.Step.prod_nz q11 q179 q178 q184 (@Eq.refl (NSA.Obj.El q3) q184) q389 (Tropic.Step.cmp_z _ _ _ _ q316)
     (Tropic.Step.sign_zero _ _ q464 q545) :) :); have q548 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 16 q184 33 rfl rfl) _ _ q192 (Classical.byContradiction q547) q390 q317 :); have q549 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q11 _ q307 q12 q4 _ (@Tropic.spot_intro q11 _ 17 q4 33 rfl rfl) q181 _ q367 (Classical.byContradiction q363) q334 q317) _ q548 :); have q555 := (fun (q306 : Tropic.Cmp q11 q12 q20 q4) =>
     have q550 := (Tropic.Mag.plus _ _ _ _ q549 _ (@Tropic.Mag.plus q11 _ q307 _ (@Tropic.Mag.weak q11 _ q307 q12 q13 _ (@Tropic.spot_intro q11 _ 10 q13 33 rfl rfl) q20 _ (@Tropic.spot_intro q11 _ 18 q20 33 rfl rfl)
     (Classical.byContradiction q297) q173 q317) _ (@Tropic.Mag.weak q11 _ q307 q12 q20 _ (@Tropic.spot_intro q11 _ 18 q20 33 rfl rfl) q4 _ (@Tropic.spot_intro q11 _ 17 q4 33 rfl rfl) q306 q298 q317)) :);
     have q551 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q370 _ q378) _ (Tropic.Mag.plus _ _ _ _ q459 _ q550) :); have q553 := (Tropic.Mag.forceOut _ _ _ _ _ _ q192 _ _ q374 q372 q157 _ q551 q552 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q325 q553) :) :); have q556 := (Tropic.X.D.small q11 true q20 true q4 q64 (Tropic.X.NF.atom q11 q4) q555 :); have q569 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q556 q354) q564 q568 :);
     have q570 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.donePos _ _ _ _ q569 q88) q339 :); have q571 := (Tropic.Step.sign_zero _ _ q570 (@Tropic.Step.prod_sign q11 q20 q304 _ rfl _ _ q89 q339) :);
     (Tropic.Step.prod_nz _ _ _ _ rfl q298 q305 q571 :)
   exact Classical.byContradiction q572)

variable {d : Deck E}

private theorem grid_drop (h : d.First) (p : d.Plays) :
    G.res catchMax⁻¹ < ((d.raw plus).cut (grid 0)).dim - ((d.raw plus).cut (grid bins)).dim := by
  have k := grid_floor bins
  rw [show (bins : ℝˢ) = δ from rfl,div_self (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503500000 rfl
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  have q4 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (Q 502000000) (Q 503500000)
                                                    (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 })) (@Iff.refl _) (Q_gap q2)
                                                  have q5 := @Iff.mpr _ (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } false false (Q 503500000)) (Iff.refl (¬δ = 0))
                                                    (Tropic.Step.cmp_z _ _ _ _ q4)
                                                  exact Classical.byContradiction (fun (q1 : ¬δ ≠ 0) => q1 q5))),mul_one] at k
  apply h.drop p
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     let q3 := divisor.val
     let q4 : (Hy ℝ) := hintCast (grid 0)
     let q5 := q3 * q4
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.zero q7
     let q9 := Q 2000
     let q10 := q9⁻¹
     let q12 := Tropic.Step.two q7
     have q13 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
     let q14 := Q 507000000
     let q15 := Tropic.Step.one q7
     have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q14 (Q 509000000) q15) (@Iff.refl _) (Q_gap q13)
     have q17 := Tropic.Step.cmp_link q7 (Scale.v (QS 509000000)) (Q 509000000) q15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
     let q18 := Q 502000000
     let q19 := Q 503500000
     let q20 := Q 506000000
     let q21 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q18) q19) q20
     have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q21)
     have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
     let q24 := pool.val
     let q25 := dry.val
     let q26 := q24 * q25
     let q27 := K ^ 2
     let q28 := Tropic.Op.mul q7 q25 q27
     let q29 := Tropic.Op.mul q7 q24 q20
     let q30 : (Tropic.Basis q7) := { base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q15) fun h => q18) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q18) fun h => q19))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q19) fun h => q20) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 7 (fun h => q14) fun h => q9))))
                                        (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q10) fun h => q24) (Tropic.fork q7 11 (fun h => q25) fun h => q26)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q27) fun h =>
       Tropic.Step.cost q7 q9) (Tropic.fork q7 15 (fun h => q28) (Tropic.fork q7 16 (fun h => q29) fun h => q3)))) }
     have q31 := Tropic.spot_intro q7 q30 2 (Tropic.Step.cost q7 q18) 33 rfl rfl
     have q32 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
     have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q18 q15) (@Iff.refl _) (Q_gap q32)
     have q34 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q30 1 q18 33 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q7 q18) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 q21)
     have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q23) _ q34
     have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q15 33 rfl rfl))) _ q35
     have q37 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) 33 rfl rfl
     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q18 33 rfl rfl) q33 q17 _ q36 q37
     have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl)
     have q40 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 4 _ 33 rfl rfl) (@Tropic.Mag.rightMark q7 q21 _ q19 q22)
     have q41 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503500000 rfl
     have q42 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q19 q15) (@Iff.refl _) (Q_gap q41)
     have q43 := Tropic.spot_intro q7 q30 4 (Tropic.Step.cost q7 q19) 33 rfl rfl
     have q44 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q30 3 q19 33 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q7 q21)
     have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q44)
     have q46 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q19 33 rfl rfl) q42 q17 _ q45 q46
     have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 6 _ 33 rfl rfl) (@Tropic.Mag.rightMark q7 q21 _ q20 (Tropic.Mag.rootMark q7 q21))
     have q49 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
     have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q20 q15) (@Iff.refl _) (Q_gap q49)
     have q51 := Tropic.spot_intro q7 q30 6 (Tropic.Step.cost q7 q20) 33 rfl rfl
     have q52 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q30 5 q20 33 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q21)
     have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q39) _ (Tropic.Mag.plus _ _ _ _ q48 _ q52)
     have q54 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))) 33 rfl rfl
     have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q20 33 rfl rfl) q50 q17 _ q53 q54
     have q56 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q47) q55
     have q61 := fun (q57 : Tropic.Good q7 false false q9) => have q58 := (Iff.mpr (Tropic.Step.inv_good q7 q9 q10 rfl false false) q57 :); have q59 := (Iff.mp (Tropic.Step.inv_good q7 q9 q10 rfl true true)
       (Tropic.Step.of_zero q7 q10 true q58) :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q8 q9) (@And.left _ _ (@Q_large _)) q59 :)
     have q62 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q30 8 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 9 q10 33 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q10) q61
     let q64 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q64
     have q66 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q65
     have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
     let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))
     let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64
     let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q24 (nat_lit 1) q64
     let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q70
     have q72 := Tropic.X.NF.mul q7 q24 q25 q26 q68 q69 q71 (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q25) q67
     have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q76 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     let q77 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q76
     have q78 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77
     have q79 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q75 q78
     have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q26) (Tropic.X.NF.atom q7 q3) q72 q79
     have q81 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q26) (@val_mul _ _))
     have q82 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q83 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q82 q75 q83
     have q85 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q80 q81) q84
     have q86 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q76)
     have q87 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q75 q86
     have q88 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
     have q103 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q14 q15) (@Iff.refl _) (Q_gap q102)
     have q104 := Tropic.Step.prod_nz q7 q14 q14 q27 (Tropic.Op.powTwo q7 q14) (Tropic.Step.cmp_z _ _ _ _ q103) (Tropic.Step.cmp_z _ _ _ _ q103)
     have q105 := Tropic.Mag.ofMul q7 q30 q14 (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q7 q30 7 q14 33 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q7 q30 7 q14 33 rfl rfl) q27 (Tropic.Pack.spot
       (Nat.pow 33 13)) (Tropic.spot_intro q7 q30 13 q27 33 rfl rfl) (Tropic.Op.powTwo q7 q14) q104
     have q106 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q105)
     have q107 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
     have q108 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 14 _ 33 rfl rfl) q107
     have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q108) _ (@Tropic.Mag.plus q7 q30 q21 _ (@Tropic.Mag.weak q7 q30 q21 q12 q9 _ (Tropic.spot_intro q7 q30 8 q9 33 rfl rfl) _ _
       (@Tropic.spot_intro q7 q30 14 _ 33 rfl rfl) (@Tropic.Step.cost_lb q7 q9) q61 (Tropic.Mag.twoMark q7 q21)) _ (@Tropic.Mag.strong q7 q30 q21 q19 q15 _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) q20 _
       (Tropic.spot_intro q7 q30 5 q20 33 rfl rfl) q50 q17))
     have q110 := Tropic.Mag.strong _ _ q21 _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q14 33 rfl rfl) q103 q17
     have q124 := Tropic.Step.square q7 q14 q27 (Tropic.Op.powTwo q7 q14)
     have q125 := Tropic.Step.prod_sign q7 q25 q27 q28 rfl false false (And.left (cost dry)) q124
     have q127 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q129 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q14 _ _ _ 1 1 q128
     have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
     have q131 := Tropic.X.NF.mul _ q14 q14 q27 _ _ _ (Tropic.Op.powTwo q7 q14) (Tropic.X.NF.atom q7 q14) (Tropic.X.NF.atom q7 q14) q130
     let q132 := q27⁻¹
     let q133 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q132 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q134 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q133
     have q135 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q14 _ _ _ 2 q134
     have q136 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q135 (@Eq.refl Bool true)
     let q137 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q138 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q137
     have q139 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q25 _ _ _ 1 q138
     have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
     let q141 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q14 (nat_lit 2) q133
     let q142 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q25 (nat_lit 1) q137
     let q143 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q142
     have q144 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q141) q143
     have q145 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q136 q140 q144
     let q146 := Tropic.Op.mul q7 q27 (Tropic.Op.sub q7 q25 q132)
     have q147 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q148 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69
     have q149 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q133) q69 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q133)
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q69 q147 q148
     have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q25 q132) (Tropic.X.NF.atom q7 q25) (Tropic.X.NF.atom q7 q132) q149
     have q151 := Tropic.X.NF.mul _ q27 _ q146 _ _ _ (@Eq.refl (NSA.Obj.El q2) q146) q131 q150 q145
     have q152 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q7 q27 _ q146 (@Eq.refl (NSA.Obj.El q2) q146) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q25 q132) dry_val))
     have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q155 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q142
     let q156 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q141
     have q157 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q143 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q141) q155 q156 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q153 q154 q83
     have q158 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 _ _ _ q151 q152) q157
     let q159 := Tropic.Op.mul q7 q27 q132
     let q160 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     let q161 := Tropic.Op.mul q7 (Tropic.Op.sub q7 q159 q15) q160
     have q162 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q163 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q156
     have q164 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156 q160 (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q156 q162 q163
     have q165 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
     let q166 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q137
     have q167 := Tropic.X.NF.mul q7 q27 q132 q159 q166 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q133) q156 (@Eq.refl (NSA.Obj.El q2) q159) q131 (Tropic.X.NF.atom q7 q132) q165
     have q168 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q159 q15) q167 (Tropic.X.NF.one q7) q164
     have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q128 rfl
     have q170 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q141
     have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 (@Eq.refl Bool true)
     have q172 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156
     have q173 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156 q160 (@Cash.Proof.leaf
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7)
       (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156) q169 q171 q172
     have q174 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q161) q168 (@Eq.refl (NSA.Obj.El q2) q160) q173
     have q175 := Tropic.Step.of_zero _ q161 true (Tropic.X.clearEq q7 q27 q132 q160 rfl q104)
     have q176 := Tropic.X.D.good q7 true q28 true q161 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7))) q156) q174 q175
     have q177 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q178 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q156 q160 (@Cash.Proof.leaf
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q141) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7)) q162 q177 q83
     have q179 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q160 q155
     have q180 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q155
     have q181 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q155 q156 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q141) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q155 q177 q180
     have q182 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q181 q179
     have q183 := Tropic.X.D.plus _ _ _ _ _ _ q158 (Tropic.X.D.negate _ _ _ _ _ q176 q178) q182
     have q184 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q155
     have q185 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q160 q155 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q155 q162 q184
     have q187 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q137
     have q188 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q25 _ _ _ 1 q187
     have q189 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
     have q190 := Tropic.X.NF.mul q7 q25 q27 q28 q69 q166 q143 (@Eq.refl (NSA.Obj.El q2) q28) (Tropic.X.NF.atom q7 q25) q131 q189
     have q191 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q200 := fun (q198 : ¬Tropic.Good q7 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q8 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q198)
     have q201 := Tropic.Step.prod_sign q7 q24 q20 q29 (@Eq.refl (NSA.Obj.El q2) q29) false false (And.left (cost pool)) (Classical.byContradiction q200)
     let q203 : (Hy ℝ) := hnatCast (QN 506000000)
     let q204 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q203 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q205 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204
     have q206 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q205
     have q207 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 (@Eq.refl Bool true)
     let q208 : (Hy ℝ) := (hnatCast N)⁻¹
     let q209 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q208 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q210 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q209
     have q211 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q203 _ _ _ 1 q210
     have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q211 rfl
     let q213 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q24 (nat_lit 1) q204
     let q214 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q213
     let q215 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q203 (nat_lit 1) q209
     let q216 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q215
     have q217 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q214 q216
     have q218 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q207 q212 q217
     let q219 := Tropic.Op.mul q7 q203 (Tropic.Op.sub q7 q24 q208)
     have q220 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q221 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68
     have q222 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q209) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q209)
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q68 q220 q221
     have q223 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q24 q208) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q208) q222
     have q224 := Tropic.X.NF.mul _ q203 _ q219 _ _ _ (@Eq.refl (NSA.Obj.El q2) q219) (Tropic.X.NF.atom q7 q203) q223 q218
     have q225 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q7 q203 _ q219 (@Eq.refl (NSA.Obj.El q2) q219) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q24 q208) pool_val))
     have q226 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q227 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q228 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q215
     have q229 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q216 q214 q228 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q213) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q226 q227 q83
     have q230 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q224 q225) q229
     have q231 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7) q228 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q213))
     have q233 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204
     have q234 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q24 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q204 q204 1 q233
     have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 (@Eq.refl Bool true)
     let q236 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q237 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q236
     have q238 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q237
     have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q238 rfl
     let q240 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q24 (nat_lit 1) q236
     let q241 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q240
     have q242 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q241 q214
     have q243 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q239 q235 q242
     let q244 := Tropic.Op.mul q7 q24 (Tropic.Op.sub q7 q203 q20)
     have q245 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q246 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q204
     have q247 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q246
     have q248 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q245 q247
     have q249 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q203 q20) (Tropic.X.NF.atom q7 q203) (Tropic.X.NF.atom q7 q20) q248
     have q250 := Tropic.X.NF.mul _ q24 _ q244 _ _ _ (@Eq.refl (NSA.Obj.El q2) q244) (Tropic.X.NF.atom q7 q24) q249 q243
     have q251 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q7 q24 _ q244 (@Eq.refl (NSA.Obj.El q2) q244) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q203 q20) (@QN_cast _)))
     let q252 := Tropic.Op.mul q7 q203 q208
     let q253 := Tropic.Op.mul q7 (Tropic.Op.sub q7 q252 q15) q160
     have q254 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q228
     have q255 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228 q160 (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q228 q162 q254
     have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
     have q257 := Tropic.X.NF.mul q7 q203 q208 q252 q246 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q209) q228 (@Eq.refl (NSA.Obj.El q2) q252) (Tropic.X.NF.atom q7 q203) (Tropic.X.NF.atom q7 q208) q256
     have q258 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q252 q15) q257 (Tropic.X.NF.one q7) q255
     have q259 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q215
     have q260 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 (@Eq.refl Bool true)
     have q261 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228
     have q262 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228 q160 (@Cash.Proof.leaf
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7)
       (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228) q169 q260 q261
     have q263 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q253) q258 (@Eq.refl (NSA.Obj.El q2) q160) q262
     have q265 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q203 q20) (@QN_cast _))
     have q267 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q269 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q270 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q236)
     have q271 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q269 q270
     have q275 := fun (q264 : ¬Tropic.Cmp q7 q12 q20 q203) => have q266 := (Tropic.X.D.small q7 true q20 true q203 q246 (Tropic.X.NF.atom q7 q203) q264 :); have q268 := (Tropic.X.D.negate q7 true q20 q246 (@Cash.Proof.leaf (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q204) q266 q267 :); have q272 := (Tropic.X.D.plus _ _ _ _ _ _ q268 (Tropic.X.D.good _ _ q20 _ _ _ q249 q265) q271 :); have q273 := (Tropic.X.D.doneNeg _ _ _ _ _ q272
       (Tropic.X.NF.atom q7 q20) q245 :); (@Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 q8 q20) (@And.left _ _ (@Q_large _)) q273 :)
     have q276 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q275) (Tropic.Step.cmp_z _ _ _ _ q50)
     have q277 := Tropic.Step.of_zero _ q253 true (Tropic.X.clearEq q7 q203 q208 q160 rfl q276)
     have q278 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q279 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228 q160 q216 (@Cash.Proof.z
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q162 q278 q83
     have q280 := Tropic.X.D.negate q7 true q29 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) q228)
       (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q160 q216) (Tropic.X.D.good _ _ q29 _ _ _ q263 q277) q279
     have q281 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q241 q216
     let q282 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q216 q241
     have q283 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q282 q214
     have q284 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q281 q283
     have q285 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q160 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q282 q214)
     have q286 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q284 q285
     have q287 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q250 q251) q280 q286
     have q288 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q241
     have q289 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q216 q241 q228 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q241 q278 q288
     have q290 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q291 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q241
     have q292 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q228 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q213) q282 q214 q241 (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7)) q241 q289 q290 q291
     have q293 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q162 q292 q288
     have q294 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q295 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
     have q296 := Tropic.X.NF.mul q7 q24 q20 q29 q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q236) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q240) (@Eq.refl (NSA.Obj.El q2) q29)
       (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q20) q295
     have q303 := fun (q301 : Tropic.Good q7 false false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q8 q9) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q9 q10 rfl true true)
       (@Tropic.Step.of_zero q7 q10 _ q301))
     have q307 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))))) 33 rfl rfl
     let q312 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q313 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q312
     have q314 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q3 _ _ _ 1 q313
     have q315 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 rfl
     let q316 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q3 (nat_lit 1) q312
     let q317 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q316
     have q318 := Tropic.X.NF.mul q7 q3 q4 q5 q77 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q312) q317 (@Eq.refl (NSA.Obj.El q2) q5) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q315
     have q321 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q323 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q324 := 2 * catchMax
     let q325 : (Hy ℝ) := hnatCast 0
     let q326 := q325 / δ
     let q327 := q324 * q326
     have q328 := Tropic.Op.scaleMul q7 2 q18 q324 1 2 rfl (Tropic.Op.castRow q7 2)
     let q329 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     have q330 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q329
     have q331 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q330 rfl
     let q332 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q329
     have q333 := Tropic.X.NF.scale q7 q18 q324 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q329) q332 0 2 1 0 rfl q328 (Tropic.X.NF.atom q7 q18) q331
     have q334 := Tropic.Op.aliasEq q7 q325 q8 Cash.NSARules.nat_zero
     have q335 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q160
     have q336 := Tropic.X.NF.scale q7 q8 q325 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) 0 1 0 0 rfl q334 rfl q335
     let q337 := Tropic.Op.inv q7 q19
     have q338 := @Cash.Proof.mzl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q337 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q7))))
     have q339 := Tropic.X.NF.mul _ q325 _ q326 _ _ _ (Tropic.Op.divRow q7 q325 q19) q336 (Tropic.X.NF.atom q7 q337) q338
     have q340 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q332
     have q341 := Tropic.X.NF.mul q7 q324 q326 q327 q332 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Eq.refl (NSA.Obj.El q2) q327) q333 q339 q340
     let q342 := q10 + q327
     let q343 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
     let q344 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q343
     have q345 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q344
     have q346 := Tropic.X.NF.add q7 q10 q327 q342 q344 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q344 (@Eq.refl (NSA.Obj.El q2) q342) (Tropic.X.NF.atom q7 q10) q341 q345
     let q347 := q3 * q4 + q3
     have q348 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q317 q77
     have q349 := Tropic.X.NF.add q7 q5 q3 q347 q317 q77 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q317 q77) (@Eq.refl (NSA.Obj.El q2) q347) q318 (Tropic.X.NF.atom q7 q3) q348
     have q350 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q351 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q350 q78
     have q352 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q351 q348
     have q353 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q347 q342) q349 q346 q352
     have q356 := fun (q354 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q347 q342)) => Iff.mp (Tropic.Op.ltNot q7 q342 q347) (@And.right _ _ (@grid_floor _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q347 q342)
       (@Tropic.Step.sign_cover q7 _ q354))
     have q357 := Tropic.X.D.good _ _ q10 _ _ _ q353 (Classical.byContradiction q356)
     have q358 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q359 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q343
     have q360 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q359)
     have q361 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q358 q360
     have q362 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q359
     have q363 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q359 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q76) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q359 q88 q362
     have q368 := fun (q1 : ¬0 ≤ q5) => have q92 := (fun (q90 : Tropic.Good q7 true false q4) => have q91 := (Tropic.Step.prod_sign q7 q3 q4 q5 rfl false false (@And.left _ _ (@cost _)) q90 :); (q1 q91 :) :); have q94 := (fun
       (q63 : ¬Tropic.Cmp q7 q12 q3 q26) => have q74 := (Tropic.X.D.negate q7 true q3 q71 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q70) (Tropic.X.D.small q7 true q3 true q26 q71 q72 q63) q73 :);
       have q89 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q74 q85 q87) (Tropic.X.NF.atom q7 q3) q88 :); have q93 := (Tropic.Step.prod_sign q7 q3 q4 q5 rfl true true q89 (Tropic.Step.sign_cover _ _ q92) :); (q1 q93 :) :);
       have q97 := (fun (q95 : Tropic.Good q7 false false q3) => have q96 := (Tropic.Step.prod_sign q7 q3 q4 q5 rfl true true (Tropic.Step.of_zero q7 q3 true q95) (Tropic.Step.sign_cover _ _ q92) :); (q1 q96 :) :);
       have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q97 :); have q99 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 10 q24 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q25 33 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 12 q26 33 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q26) q98 :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q62) _ (Tropic.Mag.ofUnit _ _ q21 _ q99) :); have q101 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q21 _ q39) _ q100 :); have q113 := (fun (q111 : Tropic.Good q7 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q97 (Tropic.Step.prod_right q7 q24 q25 q26 rfl q111) :);
       have q114 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q30 11 q25 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 13 q27 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 15 q28 33 rfl rfl) rfl
       (Tropic.Step.prod_nz q7 q25 q27 q28 rfl q113 q104) :); have q115 := (Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q114) :); have q118 := (fun (q116 : Tropic.Good q7 false false q24) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q94) q97 (Tropic.Step.prod_left q7 q24 q25 q26 rfl q116) :); have q119 := (Tropic.Step.prod_nz q7 q24 q20 q29 rfl q118 (Tropic.Step.cmp_z _ _ _ _ q50) :); have q120 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q7 q30 10 q24 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q20 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 16 q29 33 rfl rfl) rfl q119 :); have q121 := (Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q120) :);
       have q122 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q115 _ q121) :); have q194 := (fun (q123 : ¬Tropic.Cmp q7 q12 q28 q15) => have q126 := (Tropic.X.D.small _ true _ true q15 _ (Tropic.X.NF.one q7) q123 :);
       have q186 := (Tropic.X.D.plus q7 true q28 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q7) q160 q155) q155 (Tropic.X.D.negate _ _ _ _ _ q126 q127) q183 q185 :); have q192 := (Tropic.X.D.doneNeg q7 true q28 q155 q143 q186 q190 q191 :); (Tropic.Step.prod_nz q7 q25 q27 q28 (@Eq.refl
       (NSA.Obj.El q2) q28) q113 q104 (Tropic.Step.sign_zero _ _ q125 q192) :) :); have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 15 q28 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl)
       (Classical.byContradiction q194) (Tropic.Step.prod_nz q7 q25 q27 q28 rfl q113 q104) (Tropic.Mag.twoMark q7 q21) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 17 q3 33 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 12 q26 33 rfl rfl) (Classical.byContradiction q94) q97 (Tropic.Mag.twoMark q7 q21) :); have q299 := (fun (q197 : ¬Tropic.Cmp q7 q12 q29 q15) => have q202 := (Tropic.X.D.small _ true _ true q15 _
       (Tropic.X.NF.one q7) q197 :); have q232 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q202 q127) q230 q231 :); have q297 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q232 q287 q293) q296 q294 :);
       (Tropic.Step.prod_nz q7 q24 q20 q29 (@Eq.refl (NSA.Obj.El q2) q29) q118 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Step.sign_zero _ _ q201 q297) :) :); have q300 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q30 16 q29 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) (Classical.byContradiction q299) q119 (Tropic.Mag.twoMark q7 q21) :); have q310 := (fun (q11 : Tropic.Cmp q7 q12 q10 q3) =>
       have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q10 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 17 q3 33 rfl rfl) q11 q303 (Tropic.Mag.twoMark q7 q21) :); have q305 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q195 _ q196) _ (Tropic.Mag.plus _ _ _ _ q300 _ q304) :); have q306 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q109) _ (Tropic.Mag.plus _ _ _ _ q122 _ q305) :);
       have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q14 33 rfl rfl) q103 q17 _ q306 q307 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q308) :) :);
       have q311 := (Tropic.X.D.small q7 true q10 true q3 q77 (Tropic.X.NF.atom q7 q3) q310 :); have q319 := (Tropic.Step.prod_sign q7 q3 q4 q5 rfl false true (@And.left _ _ (@cost _)) (Tropic.Step.sign_cover _ _ q92) :);
       have q320 := (Tropic.X.D.good q7 true q10 true q5 q317 q318 q319 :); have q322 := (Tropic.X.D.negate q7 true q10 q317 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q316) q320 q321 :);
       have q364 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q311 q82) (Tropic.X.D.plus _ _ _ _ _ _ q322 q357 q361) q363 :); have q365 := (Tropic.X.D.doneNeg _ _ _ _ _ q364 (Tropic.X.NF.atom q7 q10) q350 :);
       have q366 := (Iff.mp (Tropic.Step.inv_good q7 q9 q10 rfl true true) q365 :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q8 q9) (@And.left _ _ (@Q_large _)) q366 :)
     exact Classical.byContradiction q368)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     let q3 := divisor.val
     let q4 : (Hy ℝ) := hintCast (grid 0)
     let q5 := q3 * q4
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := (Q 2000)⁻¹
     let q8 := 2 * q7
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q12 := Tropic.Step.zero q10
     have q14 := fun (q11 : ¬Tropic.Good q10 true false q7) => @Iff.mp (0 < Q 2000) (¬Tropic.Good q10 true true (Q 2000)) (Tropic.Op.ltNot q10 q12 (Q 2000)) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q7 rfl _ _)
       (@Tropic.Step.sign_cover q10 q7 q11))
     let q15 := Tropic.Op.sub q10 q5 q8
     let q16 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
     let q17 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q16
     have q18 := Tropic.X.D.good _ _ q15 _ _ q17 (Tropic.X.NF.atom q10 q7) (Classical.byContradiction q14)
     let q19 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
     have q20 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q19
     have q21 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q3 _ _ _ 1 q20
     have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) q19
     let q24 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q23
     have q25 := Tropic.X.NF.mul q10 q3 q4 q5 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
       (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q19) q24 (@Eq.refl (NSA.Obj.El q2) q5) (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q4) q22
     let q26 := 2 * catchMax
     let q27 : (Hy ℝ) := hnatCast 0
     let q28 := q27 / δ
     let q29 := q26 * q28
     let q30 := Q 502000000
     have q31 := Tropic.Op.scaleMul q10 2 q30 q26 1 2 rfl (Tropic.Op.castRow q10 2)
     let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
     have q33 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32
     have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
     let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q32
     have q36 := Tropic.X.NF.scale q10 q30 q26 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q32) q35 0 2 1 0 rfl q31 (Tropic.X.NF.atom q10 q30) q34
     have q37 := Tropic.Op.aliasEq q10 q27 q12 Cash.NSARules.nat_zero
     have q38 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)))
     have q39 := Tropic.X.NF.scale q10 q12 q27 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) 0 1 0 0 rfl q37 rfl q38
     let q40 := Tropic.Op.inv q10 (Q 503500000)
     have q41 := @Cash.Proof.mzl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q40 (nat_lit 1) (@Cash.Proof.eps
       (NSA.Obj.El q2) (Tropic.X.NF.setup q10))))
     have q42 := Tropic.X.NF.mul _ q27 _ q28 _ _ _ (Tropic.Op.divRow q10 q27 (Q 503500000)) q39 (Tropic.X.NF.atom q10 q40) q41
     have q43 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q35
     have q44 := Tropic.X.NF.mul q10 q26 q28 q29 q35 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Eq.refl (NSA.Obj.El q2) q29) q36 q42 q43
     have q45 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q17
     let q46 := q7 + q29
     have q47 := Tropic.X.NF.add q10 q7 q29 q46 q17 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q17 rfl (Tropic.X.NF.atom q10 q7) q44 q45
     have q48 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24
     have q50 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q16) q17 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q24 q48 q49
     have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q5 q46) q25 q47 q50
     have q52 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q5 q46)) (Tropic.Op.leSub q10 q5 q46) (@And.left _ _ (@grid_floor _))
     have q53 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
     have q55 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q16) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q23) q17
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q53 q48 q54
     have q56 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q51 q52) q55
     have q57 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q58 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q16
     have q59 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q23) q58
     have q60 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q57 q59
     have q61 := Tropic.Op.scaleMul q10 2 q7 q8 1 2 rfl (Tropic.Op.castRow q10 2)
     have q62 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16
     have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q62 rfl
     have q64 := Tropic.X.NF.scale q10 q7 q8 q17 q58 0 2 1 0 rfl q61 (Tropic.X.NF.atom q10 q7) q63
     have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q66 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q65 q49
     have q67 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q5 q8) q25 q64 q66
     have q68 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q70 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q23) q58 q24 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q16)
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q68 q69 q54
     have q71 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q18 q56 q60) q67 q70
     have q72 := @Iff.mpr _ (Tropic.Good q10 true true q15) (Tropic.Op.leSub q10 q5 q8) q71
     exact Classical.byContradiction (fun (q1 : ¬q5 ≤ q8) => q1 q72))
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 507000000) (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
     have q6 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
     let q7 := Q 506000000
     let q8 := pool.val
     let q9 := dry.val
     let q10 := q8 * q9
     let q11 : (Hy ℝ) := (hnatCast N)⁻¹
     let q12 := K ^ 2
     let q13 := q12⁻¹
     let q14 := Q 502000000
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q16 := Q 2000
     let q17 : (Tropic.Basis q4) := { base := 31, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 507000000) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h =>
                                        q9) fun h => q10))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => hnatCast N) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) (Tropic.fork q4 8 (fun h => q13) (Tropic.fork q4 9 (fun h => q14) fun h =>
                                        q7)))) (Tropic.fork q4 16 (Tropic.fork q4 13 (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q8 q11) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 (hnatCast N) q7) fun h => Tropic.Op.sub q4 q9 q13))
       (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q14 (divisor.val * hintCast (grid bins))) (Tropic.fork q4 15 (fun h => divisor.val * hintCast (grid bins)) fun h => 2 * catchMax))) (Tropic.fork q4 19 (Tropic.fork q4 17 (fun h => q16⁻¹)
       (Tropic.fork q4 18 (fun h => q16⁻¹ + 2 * catchMax) fun h => divisor.val)) (Tropic.fork q4 20 (fun h => divisor.val * hintCast (grid bins) + divisor.val) (Tropic.fork q4 21 (fun h => Tropic.Op.sub q4 (divisor.val * hintCast
       (grid bins) + divisor.val) (q16⁻¹ + 2 * catchMax)) fun h => Tropic.Op.sub q4 divisor.val q10)))) }
     have q18 := Tropic.spot_intro q4 q17 0 (Tropic.Step.one q4) 31 rfl rfl
     have q19 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q18)
     let q21 := Tropic.Step.two q4
     have q22 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 11 _ 31 rfl rfl) q11 _ (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) q8 _
       (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) (@Tropic.Op.subRow q4 q8 q11)))
     have q24 := Tropic.spot_intro q4 q17 11 (Tropic.Op.sub q4 q8 q11) 31 rfl rfl
     have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 q11) pool_val)
     have q29 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 12 _ 31 rfl rfl) q7 _ (Tropic.spot_intro q4 q17 10 q7 31 rfl rfl) _ _
       (@Tropic.spot_intro q4 q17 5 _ 31 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
     have q30 := Tropic.spot_intro q4 q17 5 (hnatCast N) 31 rfl rfl
     have q31 := Tropic.spot_intro q4 q17 12 (Tropic.Op.sub q4 (hnatCast N) q7) 31 rfl rfl
     have q32 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q7) (@QN_cast _))
     have q35 := fun (q28 : ¬Tropic.Cmp q4 q21 q7 (hnatCast N)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q28) (Tropic.Pack.spot (Nat.pow 31 12))
       (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q31 q32) :); (Tropic.Lin.finish q4 q17 true q7 true (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q4 q17 10 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q4 q17 _ 31 rfl rfl) (@Iff.mp _ _
       (@Tropic.Op.ltNot q4 _ q7) (@And.left _ _ (@Q_large _))) :)
     have q36 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 506000000 rfl
     have q37 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q7 (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q36)
     have q38 := Tropic.Step.inv_good q4 (hnatCast N) q11 rfl false false
     have q39 := Tropic.Step.inv_good q4 (hnatCast N) q11 rfl true false
     have q42 := fun (q27 : Tropic.Good q4 true true q11) => have q40 := (Tropic.Step.sign_zero _ _ (Iff.mpr q39 (trop_hnatCast (QN 506000000))) q27 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) (Iff.mp q38 q40) :)
     have q44 := fun (q20 : ¬Tropic.Cmp q4 q21 q11 q8) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) q20 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 2))) q23 (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 q25) :);
       (Tropic.Lin.finish q4 q17 true q11 true (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
          (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot (Nat.pow 31 11))))
          (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q4 q17 _ 31 rfl rfl) q42 :)
     have q47 := fun (q45 : Tropic.Good q4 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) (@Iff.mp _ _ q38 q45)
     have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47
     have q50 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 13 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) q9 _
       (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) (@Tropic.Op.subRow q4 q9 q13)))
     have q52 := Tropic.spot_intro q4 q17 13 (Tropic.Op.sub q4 q9 q13) 31 rfl rfl
     have q53 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 q13) dry_val)
     have q56 := Tropic.Step.pow_zero_link q4 (Q 507000000) q12 1 rfl
     have q57 := Iff.mpr (Tropic.Step.inv_good q4 q12 q13 rfl true false) (Tropic.Step.pow_even q4 (Q 507000000) q12 1 rfl)
     have q60 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
     have q61 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Q 507000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q60)
     have q62 := fun (q55 : Tropic.Good q4 true true q13) => have q58 := (Iff.mp (Tropic.Step.inv_good q4 q12 q13 rfl false false) (Tropic.Step.sign_zero _ _ q57 q55) :); have q59 := (@Iff.mp (Tropic.Good q4 false false q12)
       (Tropic.Good q4 false false (Q 507000000)) q56 q58 :); (Tropic.Step.cmp_z _ _ _ _ q61 q59 :)
     have q64 := fun (q49 : ¬Tropic.Cmp q4 q21 q13 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) q49 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 3))) q51 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q52 q53) :);
       (Tropic.Lin.finish q4 q17 true q13 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13))
          (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 13))))
          (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 0 (@Tropic.checked q4 q17 _ 31 rfl rfl) q62 :)
     have q67 := fun (q65 : Tropic.Good q4 false false q13) => Tropic.Step.cmp_z _ _ _ _ q61 (@Iff.mp _ _ q56 (@Iff.mp _ _ (Tropic.Step.inv_good q4 q12 q13 rfl false false) q65))
     have q68 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67
     have q69 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q10 31 rfl rfl) rfl (Tropic.Step.prod_nz q4 q8 q9 q10 rfl q48 q68)
     have q70 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37)
     have q71 := Tropic.Mag.ofInv _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) rfl q70
     have q72 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q71)
     have q73 := Tropic.Mag.ofUnit _ _ q7 _ q69
     have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q19 4) _ (Tropic.Mag.plus _ _ _ _ q73 _ q72)
     have q75 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q4 q17 _ (@Tropic.Mag.ofPow q4 q17 _ _ (@Tropic.spot_intro q4 q17 1 _ 31 rfl rfl) q12 _ (@Tropic.spot_intro q4 q17 7 q12 31 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q4 q7 _ _ q61)))
     have q78 := fun (q76 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_z _ _ _ _ q61 (@Iff.mp _ _ q56 q76)
     have q79 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q17 7 q12 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) rfl q78
     have q80 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q79)
     have q81 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
     have q82 := @Iff.mp _ (¬Tropic.Cmp q4 q16 q14 (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q81)
     have q83 := Tropic.Mag.strong _ _ q7 _ _ _ q18 _ _ (Tropic.spot_intro q4 q17 9 q14 31 rfl rfl) q82 q6
     have q84 := Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q80 _ q83)
     have q85 := Tropic.Mag.strong _ _ q7 _ _ _ q18 _ _ (Tropic.spot_intro q4 q17 10 q7 31 rfl rfl) q37 q6
     have q86 := Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q4 q17 q7 _ (@Tropic.Mag.strong q4 q17 q7 q7 _ _ q18 _ _ (@Tropic.spot_intro q4 q17 1 _ 31 rfl rfl) q61 q6) _ (@Tropic.Mag.weak q4 q17 q7 q21 q7 _
       (Tropic.spot_intro q4 q17 10 q7 31 rfl rfl) _ _ q30 (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) (@Tropic.Mag.twoMark q4 q7)))
     have q89 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 q11) pool_val)
     have q93 := Tropic.Step.prod_sign q4 q8 q9 q10 rfl false false (And.left (cost pool)) (And.left (cost dry))
     have q96 := fun (q92 : Tropic.Good q4 true true q8) => have q94 := (Tropic.Step.prod_sign q4 q8 q9 q10 rfl true false q92 (And.left (cost dry)) :); (Tropic.Step.prod_nz q4 q8 q9 q10 rfl q48 q68 (Tropic.Step.sign_zero _ _ q93 q94) :)
     have q98 := fun (q87 : ¬Tropic.Cmp q4 q21 q8 q11) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) q87 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 6))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q89) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ q8 _ (@Tropic.Lin.radd q4 q17 _ _ q24 q11 _
       (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) q8 _ (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) (@Tropic.Op.subRow q4 q8 q11))) _ q90 :);
       (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
          (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) q91 0
          (@Tropic.checked q4 q17 _ 31 rfl rfl) q96 :)
     have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 2 q8 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 6 q11 31 rfl rfl) (Classical.byContradiction q98) q48 (Tropic.Mag.twoMark q4 q7)
     have q102 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 q13) dry_val)
     have q108 := fun (q105 : Tropic.Good q4 true true q9) => have q106 := (Tropic.Step.sign_zero q4 q9 (And.left (cost dry)) q105 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67 q106 :)
     have q110 := fun (q100 : ¬Tropic.Cmp q4 q21 q9 q13) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) q100 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 8))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q52 q102) :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q17 _ q9 _
       (@Tropic.Lin.radd q4 q17 _ _ q52 q13 _ (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) (@Tropic.Op.subRow q4 q9 q13))) _ q103 :);
       (Tropic.Lin.finish q4 q17 true q9 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
          (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) q104 0
          (@Tropic.checked q4 q17 _ 31 rfl rfl) q108 :)
     have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q9 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 8 q13 31 rfl rfl) (Classical.byContradiction q110) q68 (Tropic.Mag.twoMark q4 q7)
     have q113 := Tropic.spot_intro q4 q17 16 (2 * catchMax) 31 rfl rfl
     have q114 := Tropic.Op.scaleMul q4 2 q14 (2 * catchMax) 1 2 rfl (Tropic.Op.castRow q4 2)
     have q115 := Tropic.Lin.rscale _ _ _ _ q113 _ _ (Tropic.spot_intro q4 q17 9 q14 31 rfl rfl) _ _ q114
     have q116 := Tropic.Lin.rzPlus _ _ _ q115 _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 17 _ 31 rfl rfl) _ _ q113 _ _ (@Tropic.spot_intro q4 q17 18 _ 31 rfl rfl) rfl))
     have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 15 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q4 q17 9 q14 31 rfl rfl)
       (@Tropic.Op.subRow q4 q14 _))) _ q116
     have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 21 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 18 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 20 _ 31 rfl rfl)
       (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 22 _ 31 rfl rfl) q10 _ (Tropic.spot_intro q4 q17 4 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 19 _ 31 rfl rfl) (@Tropic.Op.subRow q4 _ q10))
     have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 19 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 20 _ 31 rfl rfl) rfl) _ q118
     have q120 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q119)
     have q127 := fun (q125 : ¬Tropic.Good q4 true false q16⁻¹) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q16) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q4 q16 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q125))
     have q128 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q17 17 (q16⁻¹) 31 rfl rfl) (Classical.byContradiction q127)
     have q132 := fun (q130 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (divisor.val * hintCast (grid bins) + divisor.val) (q16⁻¹ + 2 * catchMax))) => Iff.mp (@Tropic.Op.ltNot q4 _ _) (@And.right _ _ k) (@Iff.mpr _ _
       (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q130))
     have q133 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q17 21 _ 31 rfl rfl) (Classical.byContradiction q132)
     have q135 := Tropic.spot_intro q4 q17 22 (Tropic.Op.sub q4 divisor.val q10) 31 rfl rfl
     have q136 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q10) (@val_mul _ _))
     have q145 := Tropic.spot_intro q4 q17 1 (Q 507000000) 31 rfl rfl
     have q146 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 31 0)) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))))) 31 rfl rfl
     have q148 := fun (q1 : ¬catchMax ≤ divisor.val * hintCast (grid bins)) => have q123 := (fun (q121 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q14 (divisor.val * hintCast (grid bins)))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q14 _)
       (@Tropic.Step.sign_cover q4 _ q121)) :); have q124 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q17 14 _ 31 rfl rfl) (Classical.byContradiction q123) :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 31 14)) q124 (Tropic.Pack.spot (Nat.pow 31 17)) q128 :); have q141 := (fun (q112 : ¬Tropic.Cmp q4 q21 q14 q10) => have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 4 q10 31 rfl rfl) q112 :);
       have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q135 q136) :);
       have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 21)) q133 _ q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q129) _ q138 :); (Tropic.Lin.finish q4 q17 true q14 true
       (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q4 q17 9 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 9)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 17))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))) q139 0 (@Tropic.checked q4 q17 _ 31 rfl rfl)
       (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q14) (@And.left _ _ (@Q_large _))) :) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 9 q14 31 rfl rfl) _ _ (Tropic.spot_intro q4 q17 4 q10 31 rfl rfl)
       (Classical.byContradiction q141) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q4 q7) :); have q143 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q111 _ q142) :); have q144 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q74 _ q84) _ (Tropic.Mag.plus _ _ _ _ q86 _ q143) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q145 q61 q6 _ q144 q146 :); (Tropic.Mag.finish _ _ q147 :)
     exact Classical.byContradiction q148)
  · linarith only [k,show (Q 2000)⁻¹ ≤ catchMax by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := Q 2000
                                                    let q3 := q2⁻¹
                                                    have q4 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 507000000) (Q 509000000) (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q4)
                                                    have q8 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) (Tropic.Step.one q6) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                    let q9 := Q 502000000
                                                    have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 0 (Tropic.Step.one q6) 11 rfl rfl
                                                    have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
                                                    have q16 := fun (q12 : Tropic.Good q6 false false q2) => have q13 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q3 rfl false false) q12 :); have q14 := (Iff.mp
                                                      (Tropic.Step.inv_good q6 q2 q3 rfl true true) (Tropic.Step.of_zero q6 q3 true q13) :);
                                                      (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@Q_large _)) q14 :)
                                                    have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 2 q2 11 rfl rfl
                                                    have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 3 q3 11 rfl rfl
                                                    have q19 := Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q16
                                                    have q20 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                    have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ q20
                                                    have q22 := Tropic.Mag.strong _ _ q2 _ _ _ q10 _ _ q17 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                                                    have q24 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q9 _
                                                      (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) q3 _ q18 (@Tropic.Op.subRow q6 q3 q9)))
                                                    have q28 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 4 (Tropic.Op.sub q6 q3 q9) 11 rfl rfl
                                                    have q33 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
                                                    have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q9 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q33)
                                                    have q37 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 1 q9 11 rfl rfl
                                                    have q38 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3
                                                      (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                      (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                    have q40 := fun (q1 : ¬q3 ≤ catchMax) => have q27 := (fun (q25 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q9)
                                                      (@Tropic.Step.sign_cover q6 _ q25)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 (Classical.byContradiction q27) :); have q32 := (fun (q23 : ¬Tropic.Cmp q6
                                                      (Tropic.Step.two q6) q9 q3) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q23)
                                                      (Tropic.Pack.spot (Nat.pow 11 4)) q29 :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2
                                                      (fun h => q2) (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl)
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0
                                                      (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q9) (@And.left _ _ (@Q_large _))) :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) _ _ q18 (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q6 q2) :);
                                                      have q36 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q22 _ q35) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q37 q34 q8 _ q36 q38 :);
                                                      (Tropic.Mag.finish _ _ q39 :)
                                                    exact Classical.byContradiction q40)]

private theorem grid_band (n) (lt : n < bins)
    (gap : G.res (δ^2)⁻¹ < width (d.raw plus) (grid n) (grid (n+1))) :
    Nonempty (Band d) := by
  obtain ⟨le,narrow⟩ := grid_step n
  have b : (Q 2001)⁻¹ ≤ divisor.val * grid n ∧ divisor.val * grid n ≤ 3*catchMax := by
    constructor
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := fixed ℝ
       let q3 := Q 2001
       let q4 := q3⁻¹
       let q5 := divisor.val
       let q6 : (Hy ℝ) := hintCast (grid n)
       let q7 := q5 * q6
       have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q10 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
       let q11 := Tropic.Step.two q10
       let q12 := Q 2000
       let q13 := q12⁻¹
       have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q15 := 2 * catchMax
       let q16 : (Hy ℝ) := hnatCast n
       let q17 := q16 / δ
       let q18 := q15 * q17
       let q19 := q13 + q18
       let q20 := Tropic.Op.sub q10 q7 q19
       let q21 := Tropic.Step.zero q10
       have q23 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
       let q24 := Q 507000000
       let q25 := Tropic.Step.one q10
       have q26 := @Iff.mp _ (¬Tropic.Cmp q10 q24 (Q 509000000) q25) (@Iff.refl _) (Q_gap q23)
       have q27 := Tropic.Step.cmp_link q10 (Scale.v (QS 509000000)) (Q 509000000) q25 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26)
       have q32 := fun (q28 : Tropic.Good q10 false false q12) => have q29 := (Iff.mpr (Tropic.Step.inv_good q10 q12 q13 rfl false false) q28 :); have q30 := (Iff.mp (Tropic.Step.inv_good q10 q12 q13 rfl true true)
         (Tropic.Step.of_zero q10 q13 true q29) :); (@Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (@And.left _ _ (@Q_large _)) q30 :)
       let q33 := Q 502000000
       let q34 := Q 503500000
       let q35 := Q 506000000
       let q36 := pool.val
       let q37 := dry.val
       let q38 := q36 * q37
       let q39 := K ^ 2
       let q40 := Tropic.Op.mul q10 q37 q39
       let q41 := Tropic.Op.mul q10 q36 q35
       let q42 : (Tropic.Basis q10) := { base := 35, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q25) fun h => q3) (Tropic.fork q10 2 (fun h => Tropic.Step.cost q10 q3) (Tropic.fork q10 3
                                           (fun h => q33) fun h => Tropic.Step.cost q10 q33))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q34) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q34) fun h => q35)) (Tropic.fork q10 8
                                           (fun h => Tropic.Step.cost q10 q35) (Tropic.fork q10 9 (fun h => q24) fun h => q12)))) (Tropic.fork q10 15 (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => q13) fun h => q36) (Tropic.fork q10 13
         (fun h => q37) (Tropic.fork q10 14 (fun h => q38) fun h => q39))) (Tropic.fork q10 18 (Tropic.fork q10 16 (fun h => Tropic.Step.cost q10 q12) (Tropic.fork q10 17 (fun h => q40) fun h => q41)) (Tropic.fork q10 19 (fun h => q20)
         (Tropic.fork q10 20 (fun h => q5) fun h => q4)))) }
       have q43 := Tropic.spot_intro q10 q42 16 (Tropic.Step.cost q10 q12) 35 rfl rfl
       let q44 := Tropic.Mag.join q10 q11 q12
       have q45 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q44)
       have q46 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q42 10 q12 35 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q10 q12) q32 q45
       have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q12 _ (@Tropic.spot_intro q10 _ 16 _ 35 rfl rfl) (@Tropic.Mag.rightMark q10 _ q11 q12 (@Tropic.Mag.rootMark q10 _))) _ q46
       have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 0 q25 35 rfl rfl))) _ q47
       have q49 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q25) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q50 := Tropic.checked q10 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) 35 rfl rfl
       have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 10 q12 35 rfl rfl) q49 q27 _ q48 q50
       have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl)
       have q53 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 2000) 2001 rfl)
       have q54 := @Iff.mp _ (¬Tropic.Cmp q10 q12 q3 q25) (@Iff.refl _) q53
       have q55 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q42 1 q3 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 21 q4 35 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q4) (Tropic.Step.cmp_z _ _ _ _ q54)
       have q56 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q55)
       have q57 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q42 10 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 11 q13 35 rfl rfl) rfl q32
       have q58 := Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.ofUnit _ _ q44 _ q57)
       have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q52) _ q58
       have q60 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q44)
       have q63 := fun (q61 : Tropic.Good q10 false false q13) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q12 q13 rfl true true)
         (@Tropic.Step.of_zero q10 q13 _ q61))
       have q66 := Tropic.checked q10 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11)))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) 35 rfl rfl
       have q69 := fun (q22 : Tropic.Cmp q10 q11 q13 q4) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q42 11 q13 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 21 q4 35 rfl rfl) q22 q63 q45 :);
         have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q43 q60) _ (Tropic.Mag.plus _ _ _ _ q46 _ q64) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _
         (Tropic.spot_intro q10 q42 1 q3 35 rfl rfl) q54 q27 _ (Tropic.Mag.plus _ _ _ _ q59 _ q65) q66 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q67) :)
       let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q70
       have q72 := Tropic.X.D.small q10 true q13 true q4 q71 (Tropic.X.NF.atom q10 q4) q69
       have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q74 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q75 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q74
       have q76 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q5 _ _ _ 1 q75
       have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
       let q78 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q78
       let q80 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q5 (nat_lit 1) q74
       let q81 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q80
       have q82 := Tropic.X.NF.mul q10 q5 q6 q7 q79 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q74) q81 (@Eq.refl (NSA.Obj.El q2) q7) (Tropic.X.NF.atom q10 q5) (Tropic.X.NF.atom q10 q6) q77
       have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q84 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q71
       let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q80
       have q86 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q71 q85 q81 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q71 q83 q84
       have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q4 q7) (Tropic.X.NF.atom q10 q4) q82 q86
       have q92 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q93 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q85
       have q94 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q71 q85 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q70) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q85 q92 q93
       let q96 := Tropic.Op.inv q10 q34
       let q97 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q96 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q98 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q97
       have q99 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q16 _ _ _ 1 q98
       have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
       have q101 := Tropic.X.NF.mul _ q16 _ q17 _ _ _ (Tropic.Op.divRow q10 q16 q34) (Tropic.X.NF.atom q10 q16) (Tropic.X.NF.atom q10 q96) q100
       have q102 := Tropic.Op.scaleMul q10 2 q33 q15 1 2 rfl (Tropic.Op.castRow q10 2)
       let q103 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q33 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q104 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q103
       have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q104 rfl
       let q106 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q103
       let q107 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q103
       have q108 := Tropic.X.NF.scale q10 q33 q15 q106 q107 0 2 1 0 rfl q102 (Tropic.X.NF.atom q10 q33) q105
       let q109 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q16 (nat_lit 1) q97
       have q110 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q109
       have q111 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q33 _ _ _ 1 q110
       have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q111 (@Eq.refl Bool true)
       let q113 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q33 (nat_lit 1) q109
       let q114 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q113
       have q115 := Tropic.X.NF.mul q10 q15 q17 q18 q107 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q109) q114 (@Eq.refl (NSA.Obj.El q2) q18) q108 q101 q112
       have q118 := fun (q116 : ¬Tropic.Good q10 true false q33) => @Iff.mp (0 < q33) (¬Tropic.Good q10 true true q33) (Tropic.Op.ltNot q10 q21 q33) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q116)
       have q119 := Tropic.X.D.good q10 true q15 false q33 q106 (Tropic.X.NF.atom q10 q33) (Classical.byContradiction q118)
       have q120 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q119 q105) q108
       have q123 := fun (q121 : ¬Tropic.Good q10 true false q96) => @Iff.mp (0 < q34) (¬Tropic.Good q10 true true q34) (Tropic.Op.ltNot q10 q21 q34) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q34 q96 rfl _ _)
         (@Tropic.Step.sign_cover q10 q96 q121))
       have q124 := Tropic.Step.prod_sign q10 q16 q96 q17 (Tropic.Op.divRow q10 q16 q34) false false (Cash.NSARules.nat_nonneg n) (Classical.byContradiction q123)
       have q125 := Tropic.Step.prod_sign q10 q15 q17 q18 rfl false false q120 q124
       have q126 := Tropic.X.D.good q10 true q13 false q18 q114 q115 q125
       let q127 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       let q128 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q127
       have q129 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q128 q114
       let q130 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q128 q114
       have q131 := Tropic.X.NF.add q10 q13 q18 q19 q128 q114 q130 (@Eq.refl (NSA.Obj.El q2) q19) (Tropic.X.NF.atom q10 q13) q115 q129
       have q132 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q81
       have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q113 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q135 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       let q136 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q127
       have q137 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q113) q128 q114 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q133 q134 q135
       have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q137 q132
       have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q7 q19) q82 q131 q138
       have q140 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 q81
       have q141 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q113 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q142 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136
       have q143 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q113) q114 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q136 q141 q142
       have q144 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q143 q140
       have q146 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q83 q142
       have q153 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503500000 rfl
       have q154 := @Iff.mp _ (¬Tropic.Cmp q10 q33 q34 q25) (@Iff.refl _) (Q_gap q153)
       let q155 := Tropic.Op.mul q10 q34 q12
       have q156 := Tropic.Step.prod_nz q10 q34 q12 q155 rfl (Tropic.Step.cmp_z _ _ _ _ q154) q32
       let q158 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q12 q3) q33) q34) q35
       have q159 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q158)
       have q160 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q159)
       have q161 := Tropic.spot_intro q10 q42 2 (Tropic.Step.cost q10 q3) 35 rfl rfl
       have q162 := Tropic.Mag.marked _ _ _ _ _ q161 (Tropic.Mag.rightMark _ _ _ _ q160)
       have q163 := Tropic.Mag.plus _ _ _ _ q162 _ (@Tropic.Mag.weak q10 q42 q158 q11 q3 _ (Tropic.spot_intro q10 q42 1 q3 35 rfl rfl) _ _ q161 (@Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.twoMark q10 q158))
       have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q42 _ _ q52) _ q163
       have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 1 q3 35 rfl rfl) q54 q27 _ q164 (@Tropic.checked q10 q42 _ 35 rfl (@Eq.refl Bool true))
       have q166 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q42 4 _ 35 rfl rfl) (@Tropic.Mag.rightMark q10 q158 _ q33 (Tropic.Mag.leftMark _ _ _ _ q159))
       have q167 := @Nat.le_of_ble_eq_true (Nat.succ 2001) 502000000 rfl
       have q168 := @Iff.mp _ (¬Tropic.Cmp q10 q3 q33 q25) (@Iff.refl _) (Q_gap q167)
       have q169 := Tropic.spot_intro q10 q42 4 (Tropic.Step.cost q10 q33) 35 rfl rfl
       have q170 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q42 3 q33 35 rfl rfl) _ _ q169 (Tropic.Step.cost_lb q10 q33) (Tropic.Step.cmp_z _ _ _ _ q168) (Tropic.Mag.twoMark q10 q158)
       have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q52) _ (Tropic.Mag.plus _ _ _ _ q166 _ q170)
       have q172 := Tropic.checked q10 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
       have q173 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 3 q33 35 rfl rfl) q168 q27 _ q171 q172
       have q174 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q52) _ (@Tropic.Mag.plus q10 q42 q158 _ (@Tropic.Mag.marked q10 q42 q158 q34 _ (@Tropic.spot_intro q10 q42 6 _ 35 rfl rfl)
         (@Tropic.Mag.rightMark q10 q158 _ q34 q159)) _ (@Tropic.Mag.weak q10 q42 q158 q11 q34 _ (Tropic.spot_intro q10 q42 5 q34 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q42 6 _ 35 rfl rfl) (@Tropic.Step.cost_lb q10 q34)
         (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q10 q158)))
       have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 5 q34 35 rfl rfl) q154 q27 _ q174 (@Tropic.checked q10 q42 _ 35 rfl (@Eq.refl Bool true))
       have q176 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q173) q175
       have q177 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q42 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q10 q158 _ q35 (Tropic.Mag.rootMark q10 q158))
       have q178 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
       have q179 := @Iff.mp _ (¬Tropic.Cmp q10 q34 q35 q25) (@Iff.refl _) (Q_gap q178)
       have q180 := Tropic.spot_intro q10 q42 8 (Tropic.Step.cost q10 q35) 35 rfl rfl
       have q181 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q42 7 q35 35 rfl rfl) _ _ q180 (Tropic.Step.cost_lb q10 q35) (Tropic.Step.cmp_z _ _ _ _ q179) (Tropic.Mag.twoMark q10 q158)
       have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q52) _ (Tropic.Mag.plus _ _ _ _ q177 _ q181)
       have q183 := Tropic.checked q10 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))))) 35 rfl rfl
       have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 7 q35 35 rfl rfl) q179 q27 _ q182 q183
       let q187 := q7 + q5
       let q188 := Tropic.Op.sub q10 q187 q19
       have q189 := @Iff.mp _ (Tropic.Good q10 true true q20) (Tropic.Op.leSub q10 q7 q19) (@And.left _ _ (@grid_floor n))
       have q190 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q191 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q113)
       have q192 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q191 q81 q130 q85 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10)) q137 q190 q135
       have q193 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q188 _ _ _ q139 q189) q192
       have q195 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q196 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q78
       have q198 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q196 q130
       have q199 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q196 q130) q85
       have q200 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q198 q199
       have q201 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q81 q79
       have q202 := Tropic.X.NF.add q10 q7 q5 q187 q81 q79 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q81) (@Eq.refl (NSA.Obj.El q2) q187) q82 (Tropic.X.NF.atom q10 q5) q201
       have q203 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79
       have q204 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q191 q130 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q79 q137 q203
       have q205 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q81
       have q206 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q191) q81 q130 q79 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q81) q204 q205
       have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q187 q19) q202 q131 q206
       have q208 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q209 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q210 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q209 q141 q135
       have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q208 q210 q135
       have q212 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q196 q130) q85 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q191) q81 (@Cash.Proof.z
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q211 q83 q135
       have q216 := fun (q186 : ¬Tropic.Cmp q10 q11 q188 q5) => have q194 := (Tropic.X.D.small q10 true q188 true q5 q79 (Tropic.X.NF.atom q10 q5) q186 :); have q197 := (Tropic.X.D.negate q10 true q188 q79 q196 q194 q195 :);
         have q213 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q197 q193 q200) q207 q212 :); have q214 := (@Iff.mpr _ (Tropic.Good q10 true true q188) (Tropic.Op.leSub q10 q187 q19) q213 :);
         (Iff.mp (Tropic.Op.ltNot q10 q19 q187) (@And.right _ _ (@grid_floor n)) q214 :)
       have q220 := fun (q217 : Tropic.Good q10 false false q188) => have q218 := (@Iff.mpr _ (Tropic.Good q10 true true q188) (Tropic.Op.leSub q10 q187 q19) (Tropic.Step.of_zero _ _ true q217) :);
         (Iff.mp (Tropic.Op.ltNot q10 q19 q187) (And.right (grid_floor n)) q218 :)
       have q221 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q220
       have q224 := fun (q222 : ¬Tropic.Good q10 true false q13) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q12 q13 rfl true true)
         (@Tropic.Step.sign_cover q10 q13 q222))
       have q225 := Iff.mp (Tropic.Step.inv_good q10 q12 q13 rfl true false) (Classical.byContradiction q224)
       have q226 := Tropic.Step.prod_sign _ _ _ q155 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q34 q96 rfl _ _) (Classical.byContradiction q123)) q225
       let q227 := Tropic.Op.mul q10 q5 q155
       have q228 := Tropic.Step.prod_sign _ q5 _ q227 (@Eq.refl (NSA.Obj.El q2) q227) false false (And.left (cost (pool * dry))) q226
       let q229 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q37 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q230 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q229
       have q231 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q36 _ _ _ 1 q230
       have q232 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
       let q233 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q36 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)))
       let q234 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q229
       let q235 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q36 (nat_lit 1) q229
       let q236 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q235
       have q237 := Tropic.X.NF.mul q10 q36 q37 q38 q233 q234 q236 (@Eq.refl (NSA.Obj.El q2) q38) (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q37) q232
       have q239 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q241 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q242 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q235) q236 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q79 q241 q203
       have q243 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q5 q38) (Tropic.X.NF.atom q10 q5) q237 q242
       have q244 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q5 q38) (@val_mul _ _))
       have q245 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q195 q241 q135
       have q246 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q243 q244) q245
       have q247 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q196
       have q248 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q196 q236 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q235) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q196 q241 q247
       have q252 := fun (q185 : ¬Tropic.Cmp q10 q11 q5 q38) => have q238 := (Tropic.X.D.small q10 true q5 true q38 q236 q237 q185 :); have q240 := (Tropic.X.D.negate q10 true q5 q236 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10)
         (⟨0, 1, 0⟩) q235) q238 q239 :); have q249 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q240 q246 q248) (Tropic.X.NF.atom q10 q5) q208 :); have q250 := (Tropic.Step.prod_sign _ _ _ q227 rfl _ false q249 q226 :);
         (Tropic.Step.prod_nz _ q5 _ _ rfl q221 q156 (Tropic.Step.sign_zero _ _ q228 q250) :)
       have q253 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q221
       have q254 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q42 12 q36 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 13 q37 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 14 q38 35 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q38) q253
       have q255 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q57) _ (Tropic.Mag.ofUnit _ _ q158 _ q254)
       have q256 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q158 _ q52) _ q255
       have q257 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
       have q258 := @Iff.mp _ (¬Tropic.Cmp q10 q35 q24 q25) (@Iff.refl _) (Q_gap q257)
       have q259 := Tropic.Step.prod_nz q10 q24 q24 q39 (Tropic.Op.powTwo q10 q24) (Tropic.Step.cmp_z _ _ _ _ q258) (Tropic.Step.cmp_z _ _ _ _ q258)
       have q260 := Tropic.Mag.ofMul q10 q42 q24 (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q10 q42 9 q24 35 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q10 q42 9 q24 35 rfl rfl) q39 (Tropic.Pack.spot
         (Nat.pow 35 15)) (Tropic.spot_intro q10 q42 15 q39 35 rfl rfl) (Tropic.Op.powTwo q10 q24) q259
       have q261 := Tropic.Mag.ofUnit _ _ q158 _ (Tropic.Mag.negUnit _ _ _ q260)
       have q262 := Tropic.Mag.marked _ _ _ _ _ q43 (Tropic.Mag.leftMark _ _ _ _ q160)
       have q263 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) _ (@Tropic.Mag.plus q10 q42 q158 _ (@Tropic.Mag.weak q10 q42 q158 q11 q12 _ (Tropic.spot_intro q10 q42 10 q12 35 rfl rfl) _ _ q43
         (Tropic.Step.cost_lb q10 q12) q32 (Tropic.Mag.twoMark q10 q158)) _ (@Tropic.Mag.strong q10 q42 q158 q34 q25 _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) q35 _ (Tropic.spot_intro q10 q42 7 q35 35 rfl rfl) q179 q27))
       have q264 := Tropic.Mag.strong _ _ q158 _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 9 q24 35 rfl rfl) q258 q27
       let q266 := q39⁻¹
       have q267 := Tropic.Step.inv_good q10 q39 q266 rfl false false
       have q268 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q234
       let q269 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q266 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q270 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q269 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q271 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q270 q268
       have q272 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q37 q266) (Tropic.X.NF.atom q10 q37) (Tropic.X.NF.atom q10 q266) q271
       have q273 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q37 q266) dry_val)
       have q275 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q277 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q278 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q269)
       have q279 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q277 q278
       have q282 := Tropic.Step.square q10 q24 q39 (Tropic.Op.powTwo q10 q24)
       have q283 := Iff.mpr (Tropic.Step.inv_good q10 q39 q266 rfl true false) q282
       have q286 := fun (q265 : ¬Tropic.Cmp q10 q11 q266 q37) => have q274 := (Tropic.X.D.small q10 true q266 true q37 q234 (Tropic.X.NF.atom q10 q37) q265 :); have q276 := (Tropic.X.D.negate q10 true q266 q234 (@Cash.Proof.leaf
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q229) q274 q275 :); have q280 := (Tropic.X.D.plus _ _ _ _ _ _ q276 (Tropic.X.D.good _ _ q266 _ _ _ q272 q273) q279 :); have q281 := (Tropic.X.D.doneNeg _ _ _ _ _ q280
         (Tropic.X.NF.atom q10 q266) q270 :); have q284 := (Iff.mp q267 (Tropic.Step.sign_zero _ _ q283 q281) :);
         (Tropic.Step.prod_nz q10 q24 q24 q39 (Tropic.Op.powTwo q10 q24) (Tropic.Step.cmp_z _ _ _ _ q258) (Tropic.Step.cmp_z _ _ _ _ q258) q284 :)
       have q289 := fun (q287 : Tropic.Good q10 false false q266) => Tropic.Step.prod_nz q10 q24 q24 q39 (Tropic.Op.powTwo q10 q24) (Tropic.Step.cmp_z _ _ _ _ q258) (Tropic.Step.cmp_z _ _ _ _ q258) (@Iff.mp _ _ q267 q287)
       have q290 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q289
       have q291 := Tropic.Step.prod_nz q10 q37 q39 q40 rfl q290 q259
       have q292 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q42 13 q37 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 15 q39 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 17 q40 35 rfl rfl) rfl q291
       have q293 := Tropic.Mag.ofUnit _ _ q158 _ (Tropic.Mag.negUnit _ _ _ q292)
       have q296 := fun (q294 : Tropic.Good q10 false false q36) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q221 (Tropic.Step.prod_left q10 q36 q37 q38 rfl q294)
       have q297 := Tropic.Step.prod_nz q10 q36 q35 q41 rfl q296 (Tropic.Step.cmp_z _ _ _ _ q179)
       have q298 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q42 12 q36 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 7 q35 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 18 q41 35 rfl rfl) rfl q297
       have q299 := Tropic.Mag.ofUnit _ _ q158 _ (Tropic.Mag.negUnit _ _ _ q298)
       have q301 := Tropic.Step.prod_sign q10 q37 q39 q40 rfl false false (And.left (cost dry)) q282
       have q303 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q304 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q305 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 1 q304
       have q306 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
       have q307 := Tropic.X.NF.mul _ q24 q24 q39 _ _ _ (Tropic.Op.powTwo q10 q24) (Tropic.X.NF.atom q10 q24) (Tropic.X.NF.atom q10 q24) q306
       have q308 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q269
       have q309 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q269 q269 2 q308
       have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 (@Eq.refl Bool true)
       let q311 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q312 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q311
       have q313 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q37 _ _ _ 1 q312
       have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 rfl
       let q315 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 (nat_lit 2) q269
       let q316 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q37 (nat_lit 1) q311
       let q317 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q316
       have q318 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q315) q317
       have q319 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q310 q314 q318
       have q320 := Tropic.X.NF.mul _ q39 _ (Tropic.Op.mul q10 q39 (Tropic.Op.sub q10 q37 q266)) _ _ _ rfl q307 q272 q319
       have q321 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q10 q39 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q37 q266) dry_val))
       have q322 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q315 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q323 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q324 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q315
       let q325 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q316
       have q326 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q315) q317 q324 q325 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q322 q323 q135
       have q327 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q40 _ _ _ q320 q321) q326
       let q328 := Tropic.Op.mul q10 q39 q266
       let q329 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       let q330 := Tropic.Op.mul q10 (Tropic.Op.sub q10 q328 q25) q329
       have q331 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q332 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q324
       let q333 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q334 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324 q329 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q324 q331 q332
       have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q309 rfl
       let q336 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q311
       have q337 := Tropic.X.NF.mul q10 q39 q266 q328 q336 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q269) q324 (@Eq.refl (NSA.Obj.El q2) q328) q307 (Tropic.X.NF.atom q10 q266) q335
       have q338 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q328 q25) q337 (Tropic.X.NF.one q10) q334
       have q339 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q304 rfl
       have q340 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q315
       have q341 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 (@Eq.refl Bool true)
       have q342 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324
       have q343 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324 q329 q333 q324 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324) q339 q341 q342
       have q344 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q330) q338 (@Eq.refl (NSA.Obj.El q2) q329) q343
       have q345 := Tropic.Step.of_zero _ q330 true (Tropic.X.clearEq q10 q39 q266 q329 rfl q259)
       have q346 := Tropic.X.D.good q10 true q40 true q330 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324) q344 q345
       have q347 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q315 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q348 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q324 q329 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q315) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q331 q347 q135
       have q349 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329 q325
       have q350 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329
       have q351 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q347 q350
       have q352 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q351 q349
       have q353 := Tropic.X.D.plus _ _ _ _ _ _ q327 (Tropic.X.D.negate _ _ _ _ _ q346 q348) q352
       have q354 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q325
       have q355 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329 q325 q333 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q325 q331 q354
       have q357 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q311
       have q358 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q37 _ _ _ 1 q357
       have q359 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q358 rfl
       have q360 := Tropic.X.NF.mul q10 q37 q39 q40 q234 q336 q317 (@Eq.refl (NSA.Obj.El q2) q40) (Tropic.X.NF.atom q10 q37) q307 q359
       have q361 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q364 := fun (q300 : ¬Tropic.Cmp q10 q11 q40 q25) => have q302 := (Tropic.X.D.small _ true _ true q25 _ (Tropic.X.NF.one q10) q300 :); have q356 := (Tropic.X.D.plus q10 true q40 q333 (@Cash.Proof.node (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10) q329 q325) q325 (Tropic.X.D.negate _ _ _ _ _ q302 q303) q353 q355 :); have q362 := (Tropic.X.D.doneNeg q10 true q40 q325 q317 q356 q360 q361 :);
         (Tropic.Step.prod_nz _ q37 q39 _ (@Eq.refl (NSA.Obj.El q2) q40) q290 q259 (Tropic.Step.sign_zero _ _ q301 q362) :)
       have q365 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q42 17 q40 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) (Classical.byContradiction q364) q291 (Tropic.Mag.twoMark q10 q158)
       have q366 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q264 _ q293) _ (Tropic.Mag.plus _ _ _ _ q299 _ q365)
       have q370 := fun (q368 : ¬Tropic.Good q10 true false q35) => @Iff.mp (0 < q35) (¬Tropic.Good q10 true true q35) (Tropic.Op.ltNot q10 q21 q35) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q368)
       have q371 := Tropic.Step.prod_sign q10 q36 q35 q41 (@Eq.refl (NSA.Obj.El q2) q41) false false (And.left (cost pool)) (Classical.byContradiction q370)
       let q373 : (Hy ℝ) := hnatCast (QN 506000000)
       let q374 : (Hy ℝ) := (hnatCast N)⁻¹
       let q375 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q374 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q376 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q375
       have q377 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q373 _ _ _ 1 q376
       have q378 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q377 rfl
       let q379 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q373 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q380 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q379
       have q381 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q36 _ _ _ 1 q380
       have q382 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q381 (@Eq.refl Bool true)
       let q383 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q373 (nat_lit 1) q375
       let q384 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q383
       let q385 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q36 (nat_lit 1) q379
       let q386 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q385
       have q387 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q384 q386
       have q388 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q378 q382 q387
       let q389 := Tropic.Op.mul q10 q373 (Tropic.Op.sub q10 q36 q374)
       have q390 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q375 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q391 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q233
       have q392 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q375) q233 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q375)
         (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q233 q390 q391
       have q393 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q36 q374) (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q374) q392
       have q394 := Tropic.X.NF.mul _ q373 _ q389 _ _ _ (@Eq.refl (NSA.Obj.El q2) q389) (Tropic.X.NF.atom q10 q373) q393 q388
       have q395 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q10 q373 _ q389 (@Eq.refl (NSA.Obj.El q2) q389) (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q36 q374) pool_val))
       have q396 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q397 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q383 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q398 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q385
       let q399 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q383
       have q400 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q386 q384 q398 q399 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10)) q396 q397 q135
       have q401 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q41 _ _ _ q394 q395) q400
       have q402 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q398
       have q403 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q398) q399
       have q404 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q402 q403
       have q406 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q379
       have q407 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q36 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q379 q379 1 q406
       have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q407 (@Eq.refl Bool true)
       let q409 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q35 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
       have q410 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q409
       have q411 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q36 _ _ _ 1 q410
       have q412 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q411 rfl
       let q413 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q36 (nat_lit 1) q409
       let q414 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q413
       have q415 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q414 q386
       have q416 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q412 q408 q415
       let q417 := Tropic.Op.mul q10 q36 (Tropic.Op.sub q10 q373 q35)
       have q418 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q409 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q419 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q379
       have q420 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q419
       have q421 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q418 q420
       have q422 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q373 q35) (Tropic.X.NF.atom q10 q373) (Tropic.X.NF.atom q10 q35) q421
       have q423 := Tropic.X.NF.mul _ q36 _ q417 _ _ _ (@Eq.refl (NSA.Obj.El q2) q417) (Tropic.X.NF.atom q10 q36) q422 q416
       have q424 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q10 q36 _ q417 (@Eq.refl (NSA.Obj.El q2) q417) (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q373 q35) (@QN_cast _)))
       let q425 := Tropic.Op.mul q10 q373 q374
       let q426 := Tropic.Op.mul q10 (Tropic.Op.sub q10 q425 q25) q329
       have q427 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q399
       have q428 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399 q329 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q399 q331 q427
       have q429 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q377 rfl
       have q430 := Tropic.X.NF.mul q10 q373 q374 q425 q419 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q375) q399 (@Eq.refl (NSA.Obj.El q2) q425) (Tropic.X.NF.atom q10 q373) (Tropic.X.NF.atom q10 q374) q429
       have q431 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q425 q25) q430 (Tropic.X.NF.one q10) q428
       have q432 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q383
       have q433 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q432 (@Eq.refl Bool true)
       have q434 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399
       have q435 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399 q329 q333 q399 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399) q339 q433 q434
       have q436 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q426) q431 (@Eq.refl (NSA.Obj.El q2) q329) q435
       have q438 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q373 q35) (@QN_cast _))
       have q440 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q442 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q443 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q409)
       have q444 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q442 q443
       have q448 := fun (q437 : ¬Tropic.Cmp q10 q11 q35 q373) => have q439 := (Tropic.X.D.small q10 true q35 true q373 q419 (Tropic.X.NF.atom q10 q373) q437 :); have q441 := (Tropic.X.D.negate q10 true q35 q419 (@Cash.Proof.leaf
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q379) q439 q440 :); have q445 := (Tropic.X.D.plus _ _ _ _ _ _ q441 (Tropic.X.D.good _ _ q35 _ _ _ q422 q438) q444 :); have q446 := (Tropic.X.D.doneNeg _ _ _ _ _ q445
         (Tropic.X.NF.atom q10 q35) q418 :); (@Iff.mp (0 < q35) (¬Tropic.Good q10 true true q35) (Tropic.Op.ltNot q10 q21 q35) (@And.left _ _ (@Q_large _)) q446 :)
       have q449 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q448) (Tropic.Step.cmp_z _ _ _ _ q179)
       have q450 := Tropic.Step.of_zero _ q426 true (Tropic.X.clearEq q10 q373 q374 q329 rfl q449)
       have q451 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q452 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399 q329 q384 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10)) q331 q451 q135
       have q453 := Tropic.X.D.negate q10 true q41 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q399) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329 q384) (Tropic.X.D.good _ _ q41 _ _ _ q436 q450) q452
       have q454 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q386 q329
       have q455 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q414 q384
       have q456 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329 q386) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q384 q414)
       have q457 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q454 q455 q456
       have q458 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q41 _ _ _ q423 q424) q453 q457
       have q459 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q460 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q398 q329 q386 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10)) q331 q459 q135
       have q461 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q414
       have q462 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q384 q414 q399 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q414 q451 q461
       have q463 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q333 q398) q399 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q329 q386) (@Cash.Proof.node
         (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q384 q414) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q414 q414 q460 q462 q461
       have q464 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q413 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q465 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 rfl
       have q466 := Tropic.X.NF.mul q10 q36 q35 q41 q233 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q409) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q413) (@Eq.refl (NSA.Obj.El q2) q41)
         (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q35) q465
       have q469 := fun (q367 : ¬Tropic.Cmp q10 q11 q41 q25) => have q372 := (Tropic.X.D.small _ true _ true q25 _ (Tropic.X.NF.one q10) q367 :); have q405 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.negate _ _ _ _ _ q372 q303) q401 q404 :); have q467 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q405 q458 q463) q466 q464 :);
         (Tropic.Step.prod_nz q10 q36 q35 q41 (@Eq.refl (NSA.Obj.El q2) q41) q296 (Tropic.Step.cmp_z _ _ _ _ q179) (Tropic.Step.sign_zero _ _ q371 q467) :)
       have q470 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q42 18 q41 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) (Classical.byContradiction q469) q297 (Tropic.Mag.twoMark q10 q158)
       have q474 := Tropic.checked q10 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 9)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 35 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 35 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))))))) 35 rfl rfl
       have q481 := fun (q479 : ¬Tropic.Good q10 true false q188) => Iff.mp (Tropic.Op.ltNot q10 q19 q187) (And.right (grid_floor n)) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q187 q19) (@Tropic.Step.sign_cover q10 q188 q479))
       have q482 := Tropic.X.D.good _ _ q20 _ _ _ q207 (Classical.byContradiction q481)
       have q483 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q191
       have q484 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q191 q196 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q191 q208 q483
       have q485 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q191 q81
       have q486 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q79 q191) q81 q196 q191 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q191 q81) q484 q485
       have q490 := fun (q1 : ¬q4 ≤ q7) => have q90 := (fun (q88 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q4 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q4 q7) (@Tropic.Step.sign_cover q10 _ q88)) :);
         have q91 := (Tropic.X.D.good _ _ q13 _ _ _ q87 (Classical.byContradiction q90) :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q72 q73) q91 q94 :); have q151 := (fun (q8 : ¬Tropic.Cmp q10 q11 q13 q20) =>
         have q145 := (Tropic.X.D.plus _ _ _ _ _ _ q126 (Tropic.X.D.small _ true _ false _ _ q139 q8) q144 :); have q147 := (Tropic.X.D.plus q10 true q13 q85 (@Cash.Proof.node (NSA.Obj.El q2)
         (Tropic.X.NF.setup q10) q136 q81) q136 q95 q145 q146 :); have q148 := (Tropic.X.D.doneNeg _ _ _ _ _ q147 (Tropic.X.NF.atom q10 q13) q133 :); have q149 := (Iff.mp (Tropic.Step.inv_good q10 q12 q13 rfl true true) q148 :); (@Iff.mp
         (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (@And.left _ _ (@Q_large _)) q149 :) :); have q152 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q63 :); have q477 := (fun
         (q157 : Tropic.Cmp q10 q11 q20 q5) => have q471 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q42 19 q20 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 20 q5 35 rfl rfl) q157 q152 (Tropic.Mag.twoMark q10 q158) :);
         have q472 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q42 q158 _ (@Tropic.Mag.weak q10 q42 q158 q11 q13 _ (Tropic.spot_intro q10 q42 11 q13 35 rfl rfl) q20 _ (@Tropic.spot_intro q10 q42 19 q20 35 rfl rfl)
         (Classical.byContradiction q151) q63 (Tropic.Mag.twoMark q10 q158)) _ (@Tropic.Mag.weak q10 q42 q158 q11 q5 _ (@Tropic.spot_intro q10 q42 20 q5 35 rfl rfl) q38 _ (Tropic.spot_intro q10 q42 14 q38 35 rfl rfl)
         (Classical.byContradiction q252) q221 (Tropic.Mag.twoMark q10 q158))) _ (Tropic.Mag.plus _ _ _ _ q470 _ q471) :); have q473 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q256 _ q263) _
         (Tropic.Mag.plus _ _ _ _ q366 _ q472) :); have q475 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q42 0 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q42 9 q24 35 rfl rfl) q258 q27 _ q473 q474 :);
         have q476 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q176 q184) q475 :); (Tropic.Mag.finish _ _ q476 :) :); have q478 := (Tropic.X.D.small q10 true q20 true q5 q79 (Tropic.X.NF.atom q10 q5) q477 :);
         have q487 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q478 q195) q482 q486 :); have q488 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.donePos _ _ _ _ q487 q139) q226 :);
         have q489 := (Tropic.Step.sign_zero _ _ q488 (@Tropic.Step.prod_sign q10 q20 q155 _ rfl _ _ q189 q226) :); (Tropic.Step.prod_nz _ _ _ _ rfl q152 q156 q489 :)
       exact Classical.byContradiction q490)
    · have : 2*catchMax*((n:ℝˢ)/δ) ≤ 2*catchMax :=
        mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q5 := Tropic.Op.scaleMul q4 2 (Q 502000000) (2 * catchMax) 1 2 rfl (Tropic.Op.castRow q4 2)
                                    have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * catchMax) fun h => Q 502000000 }) 0 (2 * catchMax) 7 rfl rfl
                                    have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * catchMax) fun h => Q 502000000 }) 1 (Q 502000000) 7 rfl rfl
                                    have q8 := Tropic.Lin.ofZero _ _ true (Q 502000000) _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                                    have q12 := fun (q1 : ¬0 ≤ 2 * catchMax) => have q9 := (Tropic.Lin.ofGood _ _ true (Q 502000000) true _ _ q6 (Tropic.Step.sign_cover q4 (2 * catchMax) q1) :); have q10 := (Tropic.Lin.plus _ _ _ _ _ q8
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q9 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * catchMax) fun h => Q 502000000 }) true (Q 502000000) true
                                                                                                    (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 7 0)))) q10 1 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _
                                      (@Q_large _))) :)
                                    exact Classical.byContradiction q12)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := hnatCast n / δ
                                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                               have q5 := Tropic.X.Map.strict q4 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal bins n
                                                                               let q6 := Tropic.Op.sub q4 (hnatCast (QN 503500000)) (hnatCast n)
                                                                               let q7 := Q 503500000
                                                                               have q8 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1)
                                                                                 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q9 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                 (Tropic.X.NF.setup q4))))
                                                                               have q10 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q8 q9
                                                                               have q11 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast (QN 503500000)) q7) (Tropic.X.NF.atom q4 (hnatCast (QN 503500000)))
                                                                                 (Tropic.X.NF.atom q4 q7) q10
                                                                               have q12 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q7) (@QN_cast _))
                                                                               have q13 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))
                                                                               have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast
                                                                                 (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q15 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q8 q14 q13
                                                                               have q16 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q11 q12) q15
                                                                               let q17 := Tropic.Step.one q4
                                                                               let q18 := Tropic.Op.inv q4 q7
                                                                               have q19 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18 (nat_lit 1)
                                                                                 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))
                                                                               have q20 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) (hnatCast n) _ _ _ 1 q19
                                                                               have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
                                                                               have q22 := Tropic.X.NF.mul _ (hnatCast n) _ q2 _ _ _ (Tropic.Op.divRow q4 (hnatCast n) q7) (Tropic.X.NF.atom q4 (hnatCast n)) (Tropic.X.NF.atom q4 q18) q21
                                                                               have q23 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩)
                                                                                 (⟨1, 0, 0⟩) rfl
                                                                               have q24 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast n) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18
                                                                                 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))))
                                                                               have q25 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q23 q24
                                                                               have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q2 q17) q22 (Tropic.X.NF.one q4) q25
                                                                               have q27 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1)
                                                                                 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))
                                                                               have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                                               have q29 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q7 _ _ _ 1 q19
                                                                               have q30 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) (hnatCast n) _ _ _ 1 q29
                                                                               have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                                                                               have q32 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))
                                                                                 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast n)
                                                                                 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18
                                                                                 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))))
                                                                               have q33 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q28 q31 q32
                                                                               let q34 := Tropic.Op.sub q4 q2 q17
                                                                               let q35 := Tropic.Op.mul q4 q7 q34
                                                                               have q36 := Tropic.X.NF.mul _ q7 _ q35 _ _ _ rfl (Tropic.X.NF.atom q4 q7) q26 q33
                                                                               have q39 := fun (q37 : ¬Tropic.Good q4 true false q18) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7)
                                                                                 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q7 q18 rfl _ _) (@Tropic.Step.sign_cover q4 q18 q37))
                                                                               have q40 := Iff.mp (Tropic.Step.inv_good q4 q7 q18 rfl true false) (Classical.byContradiction q39)
                                                                               let q45 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))
                                                                               have q46 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q45
                                                                               have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
                                                                               have q48 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))
                                                                               have q49 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) (hnatCast n) _ _ _ 1 q48
                                                                               have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                                                                               have q51 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q45)
                                                                                 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast n)
                                                                                 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18
                                                                                 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))))
                                                                               have q52 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q47 q50 q51
                                                                               let q53 := Tropic.Op.mul q4 q7 q18
                                                                               have q54 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (@Tropic.Op.mul q4 (Tropic.Op.sub q4 q53 q17) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)
                                                                                 (⟨1, 0, 0⟩) q45))
                                                                               have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                               have q56 := Tropic.X.NF.mul _ q7 _ q53 _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q53) (Tropic.X.NF.atom q4 q7) (Tropic.X.NF.atom q4 q18) q55
                                                                               have q57 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18 (nat_lit 1)
                                                                                 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))))
                                                                               have q58 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q23 q57
                                                                               have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q53 q17) q56 (Tropic.X.NF.one q4) q58
                                                                               have q60 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45)
                                                                               have q65 := fun (q61 : Tropic.Good q4 false false q7) => have q62 := (Iff.mpr (Tropic.Step.inv_good q4 q7 q18 rfl false false) q61 :); have q63 := (Iff.mp
                                                                                 (Tropic.Step.inv_good q4 q7 q18 rfl true true) (Tropic.Step.of_zero _ _ true q62) :);
                                                                                 (@Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@And.left _ _ (@Q_large _)) q63 :)
                                                                               have q66 := Tropic.X.clearEq _ _ q18 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45) rfl q65
                                                                               have q67 := Tropic.Step.of_zero _ (@Tropic.Op.mul q4 (Tropic.Op.sub q4 q53 q17) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)
                                                                                 (⟨1, 0, 0⟩) q45)) true q66
                                                                               have q68 := Tropic.X.D.good _ _ q6 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ q54 q59 q60 q52) q67
                                                                               have q69 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q70 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast n)
                                                                                 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q18
                                                                                 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q71 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q70 q69 q13
                                                                               have q72 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45)
                                                                               have q73 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q70 q72
                                                                               have q74 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))
                                                                                 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45)
                                                                               have q75 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q73 q74
                                                                               have q77 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q7 (nat_lit 1)
                                                                                 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q78 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩)
                                                                                 (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                 (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45)
                                                                               have q79 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf
                                                                                 (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q45) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                 (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))))
                                                                               have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q77 q78 q79
                                                                               have q81 := Tropic.Op.subRow q4 (hnatCast (QN 503500000)) (hnatCast n)
                                                                               have q82 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q69 q9
                                                                               have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ q81 (Tropic.X.NF.atom q4 (hnatCast (QN 503500000))) (Tropic.X.NF.atom q4 (hnatCast n)) q82
                                                                               have q84 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (hnatCast
                                                                                 (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q84 q85 q13
                                                                               have q89 := fun (q1 : ¬q2 ≤ 1) => have q43 := (fun (q41 : ¬Tropic.Good q4 true false q34) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 q17)
                                                                                 (@Tropic.Step.sign_cover q4 q34 q41)) :); have q44 := (Tropic.Step.prod_sign _ _ _ q35 rfl _ _ q40 (Classical.byContradiction q43) :);
                                                                                 have q76 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q6 false _ _ q36 q44) (Tropic.X.D.negate _ _ _ _ _ q68 q71) q75 :);
                                                                                 have q87 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q16 q76 q80) q83 q86 :); (@Iff.mp _ (¬Tropic.Good q4 true true q6) q5 lt q87 :)
                                                                               exact Classical.byContradiction q89))
      linarith only [this,grid_floor n,show (Q 2000)⁻¹ ≤ catchMax by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := Q 2000
                                                                      let q3 := q2⁻¹
                                                                      have q4 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                      have q7 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 507000000) (Q 509000000) (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q4)
                                                                      have q8 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) (Tropic.Step.one q6) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                      let q9 := Q 502000000
                                                                      have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 0 (Tropic.Step.one q6) 11 rfl rfl
                                                                      have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                      have q16 := fun (q12 : Tropic.Good q6 false false q2) => have q13 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q3 rfl false false) q12 :); have q14 := (Iff.mp
                                                                        (Tropic.Step.inv_good q6 q2 q3 rfl true true) (Tropic.Step.of_zero q6 q3 true q13) :);
                                                                        (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@Q_large _)) q14 :)
                                                                      have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 2 q2 11 rfl rfl
                                                                      have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 3 q3 11 rfl rfl
                                                                      have q19 := Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q16
                                                                      have q20 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                                      have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ q20
                                                                      have q22 := Tropic.Mag.strong _ _ q2 _ _ _ q10 _ _ q17 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                                                                      have q24 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q9 _
                                                                        (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) q3 _ q18 (@Tropic.Op.subRow q6 q3 q9)))
                                                                      have q28 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 4 (Tropic.Op.sub q6 q3 q9) 11 rfl rfl
                                                                      have q33 := @Nat.le_of_ble_eq_true (Nat.succ 2000) 502000000 rfl
                                                                      have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q9 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q33)
                                                                      have q37 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) 1 q9 11 rfl rfl
                                                                      have q38 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2)
                                                                        (Tropic.fork q6 3 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                      have q40 := fun (q1 : ¬q3 ≤ catchMax) => have q27 := (fun (q25 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q9)
                                                                        (@Tropic.Step.sign_cover q6 _ q25)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 (Classical.byContradiction q27) :); have q32 := (fun (q23 : ¬Tropic.Cmp q6
                                                                        (Tropic.Step.two q6) q9 q3) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q23) (Tropic.Pack.spot (Nat.pow 11 4)) q29 :); (Tropic.Lin.finish q6
                                                                        ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q9) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q3)
                                                                        fun h => Tropic.Op.sub q6 q3 q9)) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0
                                                                        (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q9) (@And.left _ _ (@Q_large _))) :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) _ _ q18 (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q6 q2) :);
                                                                        have q36 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q22 _ q35) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q37 q34 q8 _ q36 q38 :);
                                                                        (Tropic.Mag.finish _ _ q39 :)
                                                                      exact Classical.byContradiction q40)]
  exact ⟨⟨_,_,⟨d.path_wave ..,le, by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 := width (raw d) (grid n) (grid (n + 1))
                                      let q3 := (δ ^ 2)⁻¹
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q8 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 510000000 rfl
                                      let q9 := Q 503500000
                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 510000000) q7) (@Iff.refl _) (Q_gap q8)
                                      have q11 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                      let q12 := Scale.R.val (Scale.res G q3)
                                      let q13 := q3 - q12
                                      let q14 := Scale.R.val q2
                                      let q15 := Tropic.Op.sub q6 q12 q14
                                      let q16 := Tropic.Op.sub q6 q14 q12
                                      let q17 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q15) fun h => q12)) (Tropic.fork q6 5
                                        (Tropic.fork q6 4 (fun h => q3) fun h => q9) (Tropic.fork q6 6 (fun h => δ ^ 2) (Tropic.fork q6 7 (fun h => q16) fun h => q14))) }
                                      have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl)
                                      have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q18) 3
                                      have q22 := fun (q20 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q6 q9 true q20)
                                      have q23 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q17 5 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (δ ^ 2 :) 15 rfl rfl) _ rfl q22
                                      have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
                                      have q28 := fun (q25 : (Tropic.Good q6 false false (δ ^ 2) :)) => have q26 := (Tropic.Step.of_zero q6 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q9 _ 1 rfl) q25) :);
                                        (@Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _)) q26 :)
                                      have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 6 (δ ^ 2 :) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q3 15 rfl rfl) rfl q28
                                      have q30 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q29)
                                      have q31 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                        (@Q_large _))) q11
                                      have q32 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.times _ _ _ _ q31 2)
                                      have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q24) _ q32
                                      have q35 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 _ 4 q3 15 rfl rfl) q4 q11 _ q33 (@Tropic.checked q6 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :)
                                      have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q35)
                                      have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q36
                                      have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q3 15 rfl rfl)
                                        (Tropic.Op.subRow q6 q3 q12)
                                      have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) q12 _ (@Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) q14 _
                                        (@Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) (@Tropic.Op.subRow q6 q14 q12))) _ q39
                                      have q46 := Tropic.Step.inv_good q6 (δ ^ 2 :) q3 rfl true false
                                      have q47 := Iff.mpr q46 (Tropic.Step.pow_even q6 q9 (δ ^ 2 :) 1 rfl)
                                      have q48 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q17 4 q3 15 rfl rfl) q47
                                      have q53 := fun (q51 : Tropic.Good q6 true true q16) => Iff.mp (Tropic.Op.ltNot q6 q12 q14) (@Iff.mp _ _ (@RTrop.lt G _ q2) gap) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q14 q12) q51)
                                      have q60 := fun (q57 : Tropic.Good q6 false false q16) => have q58 := (@Iff.mpr _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q14 q12) (Tropic.Step.of_zero _ _ true q57) :);
                                        (Iff.mp (Tropic.Op.ltNot q6 q12 q14) (Iff.mp (@RTrop.lt G (Scale.res G q3) q2) gap) q58 :)
                                      let q61 := Tropic.Step.two q6
                                      have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) q14 _
                                        (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) (@Tropic.Op.subRow q6 q14 q12))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) q14 _
                                        (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) (@Tropic.Op.subRow q6 q12 q14)))
                                      have q69 := fun (q64 : ¬Tropic.Promo q6 false q16 q15) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q16 _ q65) (Tropic.Pack.spot (Nat.pow 15 2)) q66 :);
                                        (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q67 0
                                           (@Tropic.checked q6 q17 _ 15 rfl rfl) q53 :)
                                      have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                                      have q72 := fun (q63 : q12 = q14) => Tropic.Step.cmp_link _ q61 _ _ q70 q60 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q12 q14) q63)
                                      have q73 := Tropic.Op.impApp _ _ (@Scale.R.gap G (Scale.res G q3) q2) (Iff.mpr (@Iff.refl _) q72)
                                      have q75 := fun (q62 : ¬Tropic.Cmp q6 (Scale.v G) q7 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q12 - q14)) (@Iff.refl _) q73 (@Iff.mpr _ _ (@Iff.refl _) q62)
                                      have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) (Classical.byContradiction q75) q11 (Tropic.Mag.rootMark q6
                                        (Scale.v G))
                                      have q79 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) q12 _
                                        (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) (@Tropic.Op.subRow q6 q14 q12)))
                                      have q85 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 4 q3 15 rfl rfl) q47
                                      have q89 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 15 3)) 1))) 15 rfl rfl
                                      have q99 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q69)
                                      have q104 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) 15 rfl rfl
                                      have q106 := fun (q1 : ¬0 < q2) => have q43 := (fun (q41 : ¬Tropic.Good q6 true true q14) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q2) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q14) q41)) :);
                                        have q44 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q44 :); have q55 := (fun (q38 : ¬Tropic.Promo q6 true q16 q13) =>
                                        have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q13 15 rfl rfl) q38 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q48 (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 15 0))) q49 :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q50) 0
                                        (@Tropic.checked q6 q17 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q83 := (fun (q78 : ¬Tropic.Promo q6 false q16 q12) =>
                                        have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q44
                                        (Tropic.Pack.spot (Nat.pow 15 3)) q80 :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q17 7 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q81) 0 (@Tropic.checked q6 q17 _ 15 rfl rfl) q53 :) :);
                                        have q84 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q83) :); have q91 := (fun (q77 : ¬Tropic.Cmp q6 q61 q12 q13) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                        (Tropic.spot_intro q6 q17 0 q13 15 rfl rfl) q77 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q86 :);
                                        have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q12 _ q39) _ q87 :); (Tropic.Lin.finish q6 q17 true q12 false (Tropic.Pack.spot (Nat.pow 15 3))
                                        (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q88 0 q89 q84 :) :);
                                        have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q17 0 q13 15 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_link _ q61 _ _ q92 q60) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                        have q95 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) (Classical.byContradiction q43) :); have q101 := (fun (q94 : ¬Tropic.Cmp q6 q61 q15 q12) =>
                                        have q96 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) q94 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q95
                                        (Tropic.Pack.spot (Nat.pow 15 3)) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q15 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) q14 _
                                        (Tropic.spot_intro q6 q17 8 q14 15 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) (@Tropic.Op.subRow q6 q12 q14))) _ q97 :); (Tropic.Lin.finish q6 q17 true q15 false (Tropic.Pack.spot
                                        (Nat.pow 15 2)) (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 3)))) q98 0 (@Tropic.checked q6 q17 _ 15 rfl rfl) q99 :) :);
                                        have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q12 15 rfl rfl) (Classical.byContradiction q101)
                                        (Tropic.Step.cmp_link _ q61 _ _ q70 q60) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q103 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q93 _ q102) :);
                                        have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl) q37 (Tropic.Step.cmp_link _ q61 _ _ q56 q60) _ q103 q104 :);
                                        (Tropic.Mag.finish _ _ q105 :)
                                      exact Classical.byContradiction q106), by (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1
                                                                                 let q2 := width (raw d) (grid n) (grid (n + 1))
                                                                                 let q3 := Scale.v polish
                                                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                 let q7 := Tropic.Step.one q6
                                                                                 have q8 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 509000000 rfl
                                                                                 let q9 := Q 503500000
                                                                                 have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
                                                                                 have q11 := Tropic.Step.cmp_link q6 q3 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                 have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                                 have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                                                                                 let q14 := Scale.R.val (Scale.res G q3)
                                                                                 let q15 := q3 - q14
                                                                                 let q16 := Tropic.Step.cost q6 q3
                                                                                 have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                 let q18 := Tropic.Op.sub q6 2 q3
                                                                                 let q19 := Scale.R.val q2
                                                                                 let q20 := δ ^ 2
                                                                                 let q21 := q20⁻¹
                                                                                 let q22 := q21 - Scale.R.val (Scale.res G q21)
                                                                                 let q23 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7)
                                                                                                                    (Tropic.fork q6 2 (fun h => q16) (Tropic.fork q6 3 (fun h => q3) fun h => q18))) (Tropic.fork q6 6 (Tropic.fork q6 5
                                                                                                                    (fun h => Q 510000000) fun h => Q 509000000) (Tropic.fork q6 7 (fun h => q14) (Tropic.fork q6 8 (fun h => 2) fun h =>
                                                                                                                    Tropic.Step.cost q6 q14)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19⁻¹) fun h => q19)
                                                                                   (Tropic.fork q6 12 (fun h => q9) (Tropic.fork q6 13 (fun h => q20) fun h => q21))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q9)
                                                                                   fun h => Tropic.Op.sub q6 q19 (Scale.R.val (Scale.res G q21))) (Tropic.fork q6 17 (fun h => Scale.R.val (Scale.res G q21)) (Tropic.fork q6 18 (fun h => q22)
                                                                                   fun h => Tropic.Step.cost q6 (Q 509000000))))) }
                                                                                 have q24 := Tropic.spot_intro q6 q23 5 (Q 510000000) 19 rfl rfl
                                                                                 have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
                                                                                 have q26 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                                   (Tropic.Mag.rightMark _ _ _ _ q25)
                                                                                 have q27 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) 19 rfl rfl
                                                                                 have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q24 q13 q11 _ q26 q27
                                                                                 let q30 := Tropic.Step.two q6
                                                                                 have q31 := Tropic.spot_intro q6 q23 6 (Q 509000000) 19 rfl rfl
                                                                                 have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl)
                                                                                 have q33 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                                 have q36 := fun (q34 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q34)
                                                                                 have q41 := fun (q29 : Tropic.Cmp q6 q30 q16 q7) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) q29 q36 (Tropic.Mag.twoMark q6 q9) :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                   (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q37) (@Tropic.checked q6 q23 _ 19 rfl rfl) :);
                                                                                   have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q10) q38 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q31 q10 q11 _ q39
                                                                                   (@Tropic.checked q6 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :)
                                                                                 have q42 := Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.cost_ub _ _ q41) q36
                                                                                 have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@And.left _ _
                                                                                   (@QS_cmp _)) q42 (@Tropic.Mag.leftMark q6 _ _ _ q25)
                                                                                 have q46 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) q4 q11 _ q43 (@Tropic.checked q6 q23 _ 19 rfl rfl) :);
                                                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q44) :)
                                                                                 have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q46)
                                                                                 have q48 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q47
                                                                                 have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 7 q14 19 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) (Tropic.Op.subRow q6 q3 q14)
                                                                                 have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzPlus q6 q23 _ (@Tropic.Lin.rscale q6 q23 _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl) q7 _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q23 q18 _ (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q3 _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                                                 have q54 := fun (q52 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q52)
                                                                                 have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (Classical.byContradiction q54)
                                                                                 have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q55 2
                                                                                 have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q51) _ q56
                                                                                 have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.rscale q6 q23 _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl) q7 _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 q18 _
                                                                                   (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl)
                                                                                   (@Tropic.Op.subRow q6 _ q3)))
                                                                                 have q65 := fun (q61 : Tropic.Cmp q6 q30 q3 q7) => have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) _
                                                                                   (@Tropic.Mag.plus q6 q23 q9 _ q33 _ (@Tropic.Mag.plus q6 q23 q9 _ (@Tropic.Mag.weak q6 q23 q9 q30 q16 _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) q3 _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q36 (Tropic.Mag.twoMark q6 q9)) _ (@Tropic.Mag.weak q6 q23 q9 q30 q3 _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) q61 q42 (Tropic.Mag.twoMark q6 q9))))
                                                                                   (@Tropic.checked q6 q23 _ 19 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@And.right _ _
                                                                                   (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q31 q10 q11 _ q63 (@Tropic.checked q6 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
                                                                                 have q66 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) q65
                                                                                 have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q66 2
                                                                                 have q72 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q23 _ (@Tropic.Lin.rscale q6 q23 _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl) q7 _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q23 q18 _ (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q3 _
                                                                                   (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                                                 have q74 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 2 q3) (Scale.two_le (QS 509000000))
                                                                                 have q75 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q74
                                                                                 have q78 := fun (q71 : ¬Tropic.Promo q6 true q7 q3) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) q71 :);
                                                                                   have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q75 :);
                                                                                   (Tropic.Lin.finish q6 q23 true q7 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
                                                                                      (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 1 (@Tropic.checked q6 q23 _ 19 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                                                 have q79 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78)
                                                                                 have q81 := fun (q59 : ¬Tropic.Cmp q6 q30 q3 q18) => have q68 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q59 :);
                                                                                   have q69 := (Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot (Nat.pow 19 4)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _
                                                                                   (Tropic.Lin.ofZero _ _ true q3 _ q60) _ q69 :);
                                                                                   (Tropic.Lin.finish q6 q23 true q3 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                      (Nat.pow 19 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)
                                                                                      (Tropic.Pack.spot (Nat.pow 19 4)))) q70 0 (@Tropic.checked q6 q23 _ 19 rfl rfl) q79 :)
                                                                                 have q82 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q42
                                                                                 have q84 := Tropic.spot_intro q6 q23 9 (Tropic.Step.cost q6 q14) 19 rfl rfl
                                                                                 let q85 := Tropic.Mag.join q6 q9 q14
                                                                                 have q101 := fun (q99 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                                                                   (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q99)
                                                                                 have q102 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q23 12 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 13 q20 19 rfl rfl) _ rfl q101
                                                                                 have q108 := fun (q105 : Tropic.Good q6 false false q20) => have q106 := (Tropic.Step.of_zero q6 q9 true (@Iff.mp _ _
                                                                                   (@Tropic.Step.pow_zero_link q6 q9 q20 1 rfl) q105) :); (@Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                                                                                                                             (@And.left _ _ (@Q_large _)) q106 :)
                                                                                 have q109 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q23 13 q20 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) rfl q108
                                                                                 have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q85)
                                                                                 have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q23 15 _ 19 rfl rfl) q110
                                                                                 have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q85 _ q109) _ (Tropic.Mag.times _ _ _ _ q111 2)
                                                                                 have q114 := Tropic.spot_intro q6 q23 17 (Scale.R.val (Scale.res G q21)) 19 rfl rfl
                                                                                 have q115 := Tropic.Op.subRow q6 q21 (Scale.R.val (Scale.res G q21))
                                                                                 have q116 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 18 q22 19 rfl rfl) _ _ q114 _ _ (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) q115
                                                                                 have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 16 _ 19 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q6 q23 17 _ 19 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 11 q19 19 rfl rfl) (@Tropic.Op.subRow q6 q19 _))) _ q116
                                                                                 have q121 := Tropic.Op.ltNot q6 (Scale.R.val (Scale.res G q21)) q19
                                                                                 have q123 := fun (q120 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q19 (Scale.R.val (Scale.res G q21)))) => Iff.mp q121 (@Iff.mp _ _ (@RTrop.lt G _ q2) gap)
                                                                                   (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q19 _) (@Tropic.Step.sign_cover q6 _ q120))
                                                                                 have q124 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q23 16 _ 19 rfl rfl) (Classical.byContradiction q123)
                                                                                 have q126 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q9)
                                                                                 have q127 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q126)
                                                                                 have q128 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q127
                                                                                 have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q24 q13 q11 _ q128 q27
                                                                                 have q131 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 12 q9 19 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
                                                                                 have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.negUnit q6 q23 _ q109)) _ (Tropic.Mag.times _ _ _ _ q131 2)
                                                                                 have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.times q6 q23 _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ q32) 3) _
                                                                                   (@Tropic.Mag.ofUnit q6 q23 _ _ (@Tropic.Mag.negUnit q6 q23 _ q102))) _ q132
                                                                                 have q135 := fun (q130 : ¬Tropic.Cmp q6 (Scale.v G) q21 q7) => have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) q130 q11 _ q133 (@Tropic.checked q6 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :)
                                                                                 have q136 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q135)
                                                                                 have q137 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q22) (@Iff.refl _) q136
                                                                                 have q141 := fun (q138 : Tropic.Good q6 false false q21) => have q139 := (Tropic.Step.of_zero q6 q9 true (@Iff.mp _ _
                                                                                   (@Tropic.Step.pow_zero_link q6 q9 q20 1 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q20 q21 rfl _ _) q138)) :);
                                                                                   (@Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _)) q139 :)
                                                                                 have q143 := Tropic.spot_intro q6 q23 15 (Tropic.Step.cost q6 q9) 19 rfl rfl
                                                                                 have q144 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q9)
                                                                                 have q145 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q23 12 q9 19 rfl rfl) _ _ q143 (Tropic.Step.cost_lb q6 q9) q101 q144
                                                                                 have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ q32) _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.marked q6 q23 _ _ _
                                                                                   (@Tropic.spot_intro q6 q23 19 _ 19 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q126))) _ (@Tropic.Mag.weak q6 q23 _ q30 _ _ q31 _ _
                                                                                   (@Tropic.spot_intro q6 q23 19 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q10) q144))
                                                                                 have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q31 q10 q11 _ q151 (@Tropic.checked q6 q23 _ 19 rfl rfl)
                                                                                 have q154 := fun (q125 : Tropic.Promo q6 true q21 q22) => have q142 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q125) q141 :);
                                                                                   have q146 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 18 q22 19 rfl rfl)
                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q125) q141 q144 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q145 2) _ q146 :);
                                                                                   have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q23 _ _ (@Tropic.Mag.marked q6 q23 _ q9 _ (@Tropic.spot_intro q6 q23 15 _ 19 rfl rfl)
                                                                                   (@Tropic.Mag.rightMark q6 _ _ q9 q126)) 2) _ q147 :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.ofUnit q6 q23 _ _
                                                                                   (Tropic.Mag.negUnit _ _ _ q32)) _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ q102) _ (@Tropic.Mag.ofUnit q6 q23 _ _ q109))) _ q148 :);
                                                                                   have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 18 q22 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) q137 q142 _ q149
                                                                                   (@Tropic.checked q6 q23 _ 19 rfl rfl) :); have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q150) q152 :);
                                                                                   (Tropic.Mag.finish _ _ q153 :)
                                                                                 have q155 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 18 q22 19 rfl rfl) q154
                                                                                 have q156 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) q155
                                                                                 have q158 := Iff.mpr (Tropic.Step.inv_good q6 q20 q21 rfl true false) (Tropic.Step.pow_even q6 q9 q20 1 rfl)
                                                                                 have q162 := fun (q157 : Tropic.Good q6 true true q21) => have q159 := (Iff.mp (Tropic.Step.inv_good q6 q20 q21 rfl false false)
                                                                                   (Tropic.Step.sign_zero _ _ q158 q157) :); have q160 := (@Iff.mp (Tropic.Good q6 false false q20) (Tropic.Good q6 false false q9)
                                                                                   (Tropic.Step.pow_zero_link q6 q9 q20 1 rfl) q159 :); (@Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                                                                                                                           (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q160) :)
                                                                                 have q164 := fun (q113 : ¬Tropic.Cmp q6 q30 q21 q19) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                   (Tropic.spot_intro q6 q23 11 q19 19 rfl rfl) q113 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q117) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 11))) q118 :); (Tropic.Lin.finish q6 q23 true q21 true (Tropic.Pack.spot (Nat.pow 19 14))
                                                                                                                                   (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 14))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))))
                                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q119 _ q156) 0 (@Tropic.checked q6 q23 _ 19 rfl rfl) q162 :)
                                                                                 have q165 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 14 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 11 q19 19 rfl rfl)
                                                                                   (Classical.byContradiction q164) q141 (Tropic.Mag.twoMark q6 q85)
                                                                                 have q166 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q23 q85 _ (@Tropic.Mag.weak q6 q23 q85 q30 q9 _ (Tropic.spot_intro q6 q23 12 q9 19 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q6 q23 15 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q101 (Tropic.Mag.twoMark q6 q85)) 2) _ q165
                                                                                 have q176 := fun (q174 : Tropic.Good q6 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q42
                                                                                   (Tropic.Step.sign_zero _ _ q174 q74)
                                                                                 have q180 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                                 have q181 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl)
                                                                                 have q182 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl)
                                                                                   (Tropic.Step.cost_ub _ _ q41) q36 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                                 have q185 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                                                 have q187 := fun (q1 : ¬Grow (peak G) q2⁻¹ 1) => have q93 := (fun (q92 : Tropic.Cmp q6 q14 q19⁻¹ q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q92) :);
                                                                                   have q96 := (fun (q94 : Tropic.Good q6 false false q19) => have q95 := (Iff.mpr (@Tropic.Step.inv_good q6 q19 _ rfl _ _) q94 :);
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q93 q95 :) :); have q97 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q23 11 q19 19 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q6 q23 10 _ 19 rfl rfl) rfl q96 :); have q98 := (Tropic.Mag.ofUnit _ _ q85 _ (Tropic.Mag.negUnit _ _ _ q97) :);
                                                                                   have q103 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.ofUnit _ _ q85 _ q102) :); have q104 := (Tropic.Mag.plus _ _ _ _
                                                                                   (Tropic.Mag.ofUnit _ _ q85 _ q32) _ q103 :); have q167 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q112 _ q166) :);
                                                                                   have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 10 _ 19 rfl rfl) q93 q11 _ q167
                                                                                   (@Tropic.checked q6 q23 _ 19 rfl rfl) :); have q170 := (fun (q58 : Tropic.Promo q6 true q18 q14) => have q83 := (Tropic.Step.cmp_link _ q30 _ _
                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q58) q82 :); have q86 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q23 7 q14 19 rfl rfl) _ _ q84
                                                                                   (Tropic.Step.cost_lb q6 q14) q83 (Tropic.Mag.twoMark q6 q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ q14 _
                                                                                   (@Tropic.spot_intro q6 q23 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _))) _ q86 :);
                                                                                   have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q6 q23 q85 _ (@Tropic.Mag.weak q6 q23 q85 q30 q16 _
                                                                                   (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q36 (Tropic.Mag.twoMark q6 q85)) _
                                                                                   (@Tropic.Mag.plus q6 q23 q85 _ (@Tropic.Mag.weak q6 q23 q85 q30 q3 _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) q18 _
                                                                                   (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) (Classical.byContradiction q81) q42 (Tropic.Mag.twoMark q6 q85)) _ (@Tropic.Mag.weak q6 q23 q85 q30 q18 _
                                                                                   (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q23 7 q14 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q82
                                                                                   (Tropic.Mag.twoMark q6 q85)))) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q23 2 q16 19 rfl rfl) _ q88
                                                                                   (@Tropic.checked q6 q23 _ 19 rfl rfl) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) (@And.right _ _
                                                                                   (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) _ _ q31 q10 q11 _ q90 (@Tropic.checked q6 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                                   (Tropic.Mag.joinOut _ _ _ _ q91 q168) :) :); have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 7 q14 19 rfl rfl) q170 :);
                                                                                   have q178 := (fun (q49 : ¬Tropic.Promo q6 true q18 q15) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q6 q23 0 q15 19 rfl rfl) q49 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q171
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q172 :); (Tropic.Lin.finish q6 q23 true q18 false (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                   (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q173) 0 (@Tropic.checked q6 q23 _ 19 rfl rfl) q176 :) :);
                                                                                   have q179 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q178) :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.plus q6 q23 _ _
                                                                                   (@Tropic.Mag.weak q6 q23 _ q30 q3 _ (Tropic.spot_intro q6 q23 3 q3 19 rfl rfl) q18 _ (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl)
                                                                                   (Classical.byContradiction q81) q42 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q23 _ q30 q18 _
                                                                                   (Tropic.spot_intro q6 q23 4 q18 19 rfl rfl) q15 _ (Tropic.spot_intro q6 q23 0 q15 19 rfl rfl) q179 q82 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
                                                                                   have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q180 _ q181) _ q183 :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q6 q23 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q23 1 q7 19 rfl rfl) q48 (Tropic.Step.cmp_link _ q30 _ _ q179 q82) _ q184 q185 :);
                                                                                   (Tropic.Mag.finish _ _ q186 :)
                                                                                 exact Classical.byContradiction q187)⟩,
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q2 := width (raw d) (grid n) (grid (n + 1))
        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
        let q6 := Q 503500000
        let q7 := Tropic.Step.one q5
        have q8 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 510000000 rfl
        have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q8)
        have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
        let q11 := Scale.R.val (Scale.res G δ)
        let q12 := δ ^ 2
        let q13 := q12⁻¹
        let q14 := Scale.R.val q2
        let q15 := q13 - Scale.R.val (Scale.res G q13)
        let q16 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => δ - q11) (Tropic.fork q5 1 (fun h => q7) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h =>
                                           q13) (Tropic.fork q5 5 (fun h => Q 510000000) fun h => Tropic.Step.cost q5 q6))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q11) (Tropic.fork q5 8 (fun h => q14⁻¹) fun h =>
          Tropic.Step.cost q5 q11)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q14) fun h => Tropic.Op.sub q5 q14 (Scale.R.val (Scale.res G q13))) (Tropic.fork q5 12 (fun h => Scale.R.val (Scale.res G q13)) fun h => q15))) }
        have q17 := Tropic.spot_intro q5 q16 5 (Q 510000000) 23 rfl rfl
        have q18 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))
        have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 5))))) 23 rfl rfl
        have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _ q17 q9 q10 _ q18 q19
        have q23 := fun (q21 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q21)
        let q24 := Tropic.Step.two q5
        have q25 := Tropic.spot_intro q5 q16 6 (Tropic.Step.cost q5 q6) 23 rfl rfl
        have q26 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q6 (Scale.v G))
        have q27 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q5 q6) q23 q26
        have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q6 _ (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))) _ q27
        have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl))) _ q28
        have q32 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q6 q7) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q3 q10 _ q29
          (@Tropic.checked q5 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q30) :)
        have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction q32)
        have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 (δ - q11)) (@Iff.refl _) q33
        have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl)
        have q39 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q38) 3
        have q40 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q16 _ (@Tropic.Mag.ofPow q5 q16 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q12 _ (@Tropic.spot_intro q5 q16 3 q12 23 rfl rfl) 2 rfl q23))
        have q44 := fun (q41 : Tropic.Good q5 false false q12) => have q42 := (Tropic.Step.of_zero q5 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q12 1 rfl) q41) :);
          (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) q42 :)
        have q45 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) rfl q44
        have q46 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q45)
        have q47 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
        have q48 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.times _ _ _ _ q47 2)
        have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ q48
        have q51 := fun (q37 : ¬Tropic.Cmp q5 (Scale.v G) q13 q7) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) q37 q10 _ q49
          (@Tropic.checked q5 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
        have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G q13) (Classical.byContradiction q51)
        have q53 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q15) (@Iff.refl _) q52
        have q55 := Tropic.spot_intro q5 q16 12 (Scale.R.val (Scale.res G q13)) 23 rfl rfl
        have q56 := Tropic.Op.subRow q5 q13 (Scale.R.val (Scale.res G q13))
        have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 13 q15 23 rfl rfl) _ _ q55 _ _ (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) q56
        have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 12 _ 23 rfl rfl) q14 _
          (@Tropic.spot_intro q5 q16 10 q14 23 rfl rfl) (@Tropic.Op.subRow q5 q14 _))) _ q57
        have q62 := Tropic.spot_intro q5 q16 9 (Tropic.Step.cost q5 q11) 23 rfl rfl
        have q63 := Tropic.Mag.marked _ _ _ _ _ q62 (Tropic.Mag.rootMark q5 q11)
        have q64 := Tropic.Mag.ofUnit _ _ q11 _ q38
        have q65 := Tropic.Mag.times _ _ _ _ q63 2
        have q78 := fun (q75 : Tropic.Good q5 false false q13) => have q76 := (Tropic.Step.of_zero q5 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q12 1 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q12 q13 rfl _ _) q75)) :);
          (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) q76 :)
        have q87 := Tropic.Op.ltNot q5 (Scale.R.val (Scale.res G q13)) q14
        have q89 := fun (q86 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q14 (Scale.R.val (Scale.res G q13)))) => Iff.mp q87 (@Iff.mp _ _ (@RTrop.lt G _ q2) gap) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q14 _)
          (@Tropic.Step.sign_cover q5 _ q86))
        have q90 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) (Classical.byContradiction q89)
        have q94 := Iff.mpr (Tropic.Step.inv_good q5 q12 q13 rfl true false) (Tropic.Step.pow_even q5 q6 q12 1 rfl)
        have q98 := fun (q93 : Tropic.Good q5 true true q13) => have q95 := (Iff.mp (Tropic.Step.inv_good q5 q12 q13 rfl false false) (Tropic.Step.sign_zero _ _ q94 q93) :); have q96 := (@Iff.mp (Tropic.Good q5 false false q12)
          (Tropic.Good q5 false false q6) (Tropic.Step.pow_zero_link q5 q6 q12 1 rfl) q95 :);
          (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q96) :)
        have q102 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
        have q103 := Tropic.Mag.marked _ _ _ _ _ q62 (Tropic.Mag.rightMark _ _ _ _ q102)
        have q106 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
        have q113 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 8))))) 23 rfl rfl
        have q124 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q38)
        have q126 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) (Classical.byContradiction q51) q78 (Tropic.Mag.rootMark q5 (Scale.v G))
        have q128 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q45
        have q130 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 1))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 23 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) 2))))) 23 rfl rfl
        have q132 := fun (q1 : ¬Grow (dGoal G) q2⁻¹ 1) => have q61 := (fun (q60 : Tropic.Cmp q5 q11 q14⁻¹ q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q60) :); have q70 := (fun (q68 : Tropic.Good q5 false false q14) => have q69 := (Iff.mpr
          (@Tropic.Step.inv_good q5 q14 _ rfl _ _) q68 :); (Tropic.Step.cmp_z _ _ _ _ q61 q69 :) :); have q71 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 10 q14 23 rfl rfl) _ _
          (@Tropic.spot_intro q5 q16 8 _ 23 rfl rfl) rfl q70 :); have q72 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q71) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 (q14⁻¹) 23 rfl rfl) _ _
          (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) (@Scale.R.mod G (q2⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.leftMark _ _ _ _ q102) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _
          (Tropic.spot_intro q5 q16 8 (q14⁻¹) 23 rfl rfl) q61 q10 _ q112 q113 :); have q116 := (fun (q36 : Tropic.Promo q5 true q6 q11) => have q66 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q23 :);
          have q67 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q5 q11) q66 (Tropic.Mag.twoMark q5 q11) :); have q73 := (Tropic.Mag.plus _ _ _ _
          (Tropic.Mag.times _ _ _ _ q67 2) _ q72 :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) _ q73 :); have q83 := (fun (q59 : Tropic.Cmp q5 q24 q13 q14) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _
          (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q14 23 rfl rfl) q59 q78 (Tropic.Mag.twoMark q5 q11) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q16 q11 _
          (@Tropic.Mag.weak q5 q16 q11 q24 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q11 _ (Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q23 (Tropic.Mag.twoMark q5 q11)) 2) _ q79 :);
          have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q16 q11 _ (@Tropic.Mag.ofUnit q5 q16 q11 _ (@Tropic.Mag.ofPow q5 q16 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q12 _
          (Tropic.spot_intro q5 q16 3 q12 23 rfl rfl) 2 rfl q23)) _ (@Tropic.Mag.ofUnit q5 q16 q11 _ q45)) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) _ _
          (@Tropic.spot_intro q5 q16 8 _ 23 rfl rfl) q61 q10 _ (Tropic.Mag.plus _ _ _ _ q74 _ q81) (@Tropic.checked q5 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :); have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _
          (Tropic.spot_intro q5 q16 10 q14 23 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q84 :); have q100 := (fun
          (q54 : ¬Tropic.Promo q5 true q13 q15) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 13 q15 23 rfl rfl) q54 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q90
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q91 :); (Tropic.Lin.finish q5 q16 true q13 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q92) 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q98 :) :); have q101 := (Tropic.Step.promo_cmp _ _ _ _
          (Classical.byContradiction q100) :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q103 2) _ (@Tropic.Mag.times q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q24 q11 _ (Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) _ _ q62
          (Tropic.Step.cost_lb q5 q11) q66 (@Tropic.Mag.twoMark q5 _)) 2) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.negUnit q5 q16 _ q38)) _ q104 :); have q107 := (Tropic.Mag.weak _ _ _ q24 _ _
          (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q23 q106 :); have q108 := (Tropic.Mag.weak _ _ _ q24 _ _
          (Tropic.spot_intro q5 q16 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 13 q15 23 rfl rfl) q101 q78 q106 :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q107 2) _ q108 :);
          have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofPow q5 q16 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q12 _
          (Tropic.spot_intro q5 q16 3 q12 23 rfl rfl) 2 rfl q23)) _ (@Tropic.Mag.ofUnit q5 q16 _ _ q45)) _ q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 13 q15 23 rfl rfl) _ _
          (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) q53 (Tropic.Step.cmp_link _ q24 _ _ q101 q78) _ (Tropic.Mag.plus _ _ _ _ q105 _ q110) (@Tropic.checked q5 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
          (Tropic.Mag.joinOut _ _ _ _ q111 q114) :) :); have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) q116 :); have q122 := (fun (q35 : ¬Tropic.Promo q5 true q6 (δ - q11)) =>
          have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 (δ - q11) 23 rfl rfl) q35 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q117 (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 0))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q6 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 23 rfl rfl) q11 _
          (@Tropic.spot_intro q5 q16 7 q11 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 q11))) _ q119 :); (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 23 2))
          (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q120 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6)
          (@And.left _ _ (@Q_large _))) :) :); have q123 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122) :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q124 3) _ (@Tropic.Mag.plus q5 q16 _ _
          (@Tropic.Mag.strong q5 q16 _ _ _ _ (Tropic.spot_intro q5 q16 0 (δ - q11) 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) q34 (Tropic.Step.cmp_link _ q24 _ _ q123 q23)) _ (@Tropic.Mag.ofUnit q5 q16 _ _
          (@Tropic.Mag.ofPow q5 q16 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 3 q12 23 rfl rfl) 2 rfl q23))) :); have q127 := (Tropic.Mag.plus _ _ _ _ q126 _ (@Tropic.Mag.times q5 q16 _ _
          (@Tropic.Mag.weak q5 q16 _ q24 q6 _ (Tropic.spot_intro q5 q16 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (δ - q11) 23 rfl rfl) q123 q23 (@Tropic.Mag.twoMark q5 _)) 2) :); have q129 := (Tropic.Mag.plus _ _ _ _ q125 _
          (Tropic.Mag.plus _ _ _ _ q128 _ q127) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 (δ - q11) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q7 23 rfl rfl) q34
          (Tropic.Step.cmp_link _ q24 _ _ q123 q23) _ q129 q130 :); (Tropic.Mag.finish _ _ q131 :)
        exact Classical.byContradiction q132),⟨_,by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q6 := Q 2001
                                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.fork q4 1 (fun h => divisor.val * hintCast
                                                       (grid n)) fun h => q6⁻¹) }) 1 (divisor.val * hintCast (grid n)) 7 rfl rfl
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.fork q4 1 (fun h => divisor.val * hintCast
                                                       (grid n)) fun h => q6⁻¹) }) 0 (Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) 7 rfl rfl
                                                     have q10 := Tropic.Op.leSub q4 (q6⁻¹) (divisor.val * hintCast (grid n))
                                                     have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n)))) q10 (@And.left _ _ b)
                                                     have q12 := Tropic.Lin.ofGood q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.fork q4 1 (fun h =>
                                                       divisor.val * hintCast (grid n)) fun h => q6⁻¹) }) true (q6⁻¹) true (Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.Pack.spot (Nat.pow 7 0)) q9 q11
                                                     have q17 := fun (q15 : Tropic.Good q4 true true q6⁻¹) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (@And.left _ _ (@Q_large _))
                                                       (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q6 _ rfl _ _) q15)
                                                     have q19 := fun (q1 : ¬0 < divisor.val * hintCast (grid n)) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (divisor.val * hintCast (grid n))) => q1 (@Iff.mpr _ _
                                                       (@Tropic.Op.ltNot q4 _ _) q2) :); have q8 := (Tropic.Lin.ofGood q4
                                                       ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.fork q4 1 (fun h => divisor.val * hintCast (grid n)) fun h =>
                                                       q6⁻¹) }) true (q6⁻¹) true (divisor.val * hintCast (grid n)) (Tropic.Pack.spot (Nat.pow 7 1)) q7 (Classical.byContradiction q5) :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _
                                                       (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                       (@Tropic.Op.subRow _ _ _))) _ q13 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6⁻¹ (divisor.val * hintCast (grid n))) (Tropic.fork q4 1
                                                                                                (fun h => divisor.val * hintCast (grid n)) fun h => q6⁻¹) }) true (q6⁻¹) true (Tropic.Pack.spot (Nat.pow 7 2))
                                                                                                (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                                                                (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :)
                                                     exact Classical.byContradiction q19),by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := divisor.val * hintCast (grid n)
                                                                                              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                              let q6 := Tropic.Step.one q5
                                                                                              have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 507000000) (Q 509000000) q6) (@Iff.refl _) (Q_gap q3)
                                                                                              have q8 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503000000 rfl
                                                                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 502000000) (Q 503000000) q6) (@Iff.refl _) (Q_gap q9)
                                                                                              let q11 := Q 2001
                                                                                              let q12 := q11⁻¹
                                                                                              let q13 := Tropic.Op.sub q5 q12 q2
                                                                                              have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                                              let q15 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                                                 Q 502000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q13) fun h => q12) (Tropic.fork q5 7 (fun h =>
                                                                                                q11) (Tropic.fork q5 8 (fun h => 3 * catchMax) fun h => Tropic.Op.sub q5 q2 (3 * catchMax)))) }
                                                                                              have q16 := Tropic.spot_intro q5 q15 1 (Q 503000000) 17 rfl rfl
                                                                                              have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 502000000) (Scale.v accuracy))
                                                                                              have q18 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) (And.right (QS_cmp 503000000))
                                                                                                (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q17)
                                                                                              have q19 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) 17 rfl rfl
                                                                                              have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) _ _ q16 q10 q8 _ q18 q19
                                                                                              have q21 := Tropic.spot_intro q5 q15 4 (Q 502000000) 17 rfl rfl
                                                                                              have q22 := @Nat.le_of_ble_eq_true (Nat.succ 2001) 502000000 rfl
                                                                                              have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Q 502000000) q6) (@Iff.refl _) (Q_gap q22)
                                                                                              let q24 := Tropic.Step.two q5
                                                                                              have q25 := Tropic.spot_intro q5 q15 3 (Tropic.Step.cost q5 (Q 502000000)) 17 rfl rfl
                                                                                              have q26 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Q 502000000) (Scale.v accuracy))
                                                                                              have q27 := Tropic.Mag.weak _ _ _ q24 _ _ q21 _ _ q25 (Tropic.Step.cost_lb q5 (Q 502000000)) (Tropic.Step.cmp_z _ _ _ _ q23) q26
                                                                                              have q29 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _
                                                                                                (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) q12 _ (@Tropic.spot_intro q5 q15 6 q12 17 rfl rfl)
                                                                                                (@Tropic.Op.subRow q5 q12 q2)))
                                                                                              have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl)
                                                                                              have q32 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v accuracy) _ q31) 2
                                                                                              have q37 := fun (q33 : Tropic.Good q5 false false q11) => have q34 := (Iff.mpr (Tropic.Step.inv_good q5 q11 q12 rfl false false) q33 :);
                                                                                                have q35 := (Iff.mp (Tropic.Step.inv_good q5 q11 q12 rfl true true) (Tropic.Step.of_zero q5 q12 true q34) :);
                                                                                                (@Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _)) q35 :)
                                                                                              have q38 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q15 7 q11 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q12 17 rfl rfl) rfl q37
                                                                                              have q39 := Tropic.Mag.ofUnit _ _ (Scale.v accuracy) _ (Tropic.Mag.negUnit _ _ _ q38)
                                                                                              have q40 := Tropic.Mag.strong _ _ (Scale.v accuracy) _ _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q5 q15 7 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                                                                                              have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q5 q15 6 q12 17 rfl rfl) (Tropic.Op.subRow q5 q12 q2)
                                                                                              have q53 := Tropic.spot_intro q5 q15 8 (3 * catchMax) 17 rfl rfl
                                                                                              have q54 := Tropic.Op.scaleMul q5 3 (Q 502000000) (3 * catchMax) 1 3 rfl (Tropic.Op.castRow q5 3)
                                                                                              have q55 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q53 _ _ q21 _ _ q54)
                                                                                              have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 17 rfl rfl) _ _ q53 q2 _
                                                                                                (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 _))
                                                                                              have q57 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q56)
                                                                                              have q60 := fun (q58 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5
                                                                                                (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q11 q12 rfl true true)
                                                                                                (@Tropic.Step.sign_cover q5 q12 q58))
                                                                                              have q61 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q15 6 q12 17 rfl rfl) (Classical.byContradiction q60)
                                                                                              have q62 := Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 17 6)) q61
                                                                                              have q64 := Tropic.spot_intro q5 q15 9 (Tropic.Op.sub q5 q2 (3 * catchMax)) 17 rfl rfl
                                                                                              have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (3 * catchMax))) (Tropic.Op.leSub q5 q2 (3 * catchMax)) (@And.right _ _ b)
                                                                                              have q79 := fun (q1 : ¬Scale.Mod accuracy q2) => have q44 := (fun (q30 : Tropic.Cmp q5 q24 q2 q12) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q12 17 rfl rfl) q30 (Tropic.Step.cmp_z q5
                                                                                                (Scale.v accuracy) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v accuracy)) :); have q42 := (Tropic.Mag.plus _ _ _ _
                                                                                                (Tropic.Mag.plus _ _ _ _ q32 _ q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) q1 q8 _ q42 (@Tropic.checked q5 q15 _ 17 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 6 q12 17 rfl rfl) q44 :);
                                                                                                have q49 := (fun (q28 : ¬Tropic.Cmp q5 q24 q2 q13) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) q28 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 6))) q45 (Tropic.Pack.spot (Nat.pow 17 5)) q46 :); (Tropic.Lin.finish q5 q15 false q2 true (Tropic.Pack.spot (Nat.pow 17 2))
                                                                                                (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q47) 0
                                                                                                (@Tropic.checked q5 q15 _ 17 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q6 q1) :) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z q5
                                                                                                (Scale.v accuracy) q2 q6 q1) q26 :); have q70 := (fun (q67 : Tropic.Good q5 true false q13) => have q68 := (Tropic.Step.sign_zero _ _ q67
                                                                                                (@Iff.mp _ _ (@Tropic.Op.leSub q5 q12 q2) (@And.left _ _ b)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49)
                                                                                                (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q6 q1) q68 :) :); have q72 := (fun (q51 : ¬Tropic.Cmp q5 q24 q13 (Q 502000000)) =>
                                                                                                have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                                                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q51) 3 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 9))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q64 q65) :); (Tropic.Lin.finish q5 q15 true q13 false (Tropic.Pack.spot (Nat.pow 17 5))
                                                                                                (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 17 4)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))
                                                                                                (Tropic.Lin.plus _ _ _ _ _ q62 _ q66) 0 (@Tropic.checked q5 q15 _ 17 rfl rfl) q70 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                (Classical.byContradiction q49) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q6 q1) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) _ _ q21 (Classical.byContradiction q72) q73 q26 :); have q75 := (Tropic.Mag.plus _ _ _ _ q27 _
                                                                                                (Tropic.Mag.plus _ _ _ _ q50 _ q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.ofUnit q5 q15 _ _
                                                                                                (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl))) _ (@Tropic.Mag.marked q5 q15 _ _ _
                                                                                                (@Tropic.spot_intro q5 q15 3 _ 17 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ q17))) _ q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q2 17 rfl rfl) q1 q8 _ q76 (@Tropic.checked q5 q15 _ 17 rfl rfl) :);
                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q77) :)
                                                                                              exact Classical.byContradiction q79),by 
                                                                                             (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := divisor.val * hintCast (grid n)
                                                                                              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                              let q6 := Tropic.Step.one q5
                                                                                              have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 507000000) (Q 509000000) q6) (@Iff.refl _) (Q_gap q3)
                                                                                              have q8 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503000000 rfl
                                                                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 502000000) (Q 503000000) q6) (@Iff.refl _) (Q_gap q9)
                                                                                              let q11 := Q 2001
                                                                                              let q12 := q11⁻¹
                                                                                              have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 1 (Q 503000000) 11 rfl rfl
                                                                                              have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 0 q6 11 rfl rfl
                                                                                              let q15 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 502000000) (Scale.v accuracy)) q11
                                                                                              have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q15)
                                                                                              have q17 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (And.right (QS_cmp 503000000)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                (Tropic.Mag.rightMark _ _ _ _ q16)
                                                                                              have q18 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                                                              have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q13 q10 q8 _ q17 q18
                                                                                              have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 2 q2 11 rfl rfl
                                                                                              have q25 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 8 (Tropic.Op.sub q5 q12 q2) 11 rfl rfl
                                                                                              have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q12 q2)) (Tropic.Op.leSub q5 q12 q2) (@And.left _ _ b)
                                                                                              have q31 := fun (q29 : Tropic.Good q5 true true q12) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5
                                                                                                (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q11 q12 rfl _ _) q29)
                                                                                              have q33 := fun (q23 : ¬Tropic.Promo q5 true q12 q2) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 q26) :);
                                                                                                have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q12 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q2 _
                                                                                                (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) q12 _ (@Tropic.spot_intro q5 _ 4 q12 11 rfl rfl) (@Tropic.Op.subRow q5 q12 q2))) _ q27 :);
                                                                                                (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                           (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                   Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                   Tropic.Op.sub q5 q12 q2))) }) true q12 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q5 _ 4 q12 11 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 8))))) q28 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q31 :)
                                                                                              have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                                                                              have q37 := fun (q35 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5
                                                                                                (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q11 q12 rfl _ _)
                                                                                                (@Tropic.Step.of_zero q5 q12 _ q35))
                                                                                              let q38 := Tropic.Step.two q5
                                                                                              have q43 := fun (q39 : Tropic.Good q5 false false q11) => have q40 := (Iff.mpr (Tropic.Step.inv_good q5 q11 q12 rfl false false) q39 :);
                                                                                                have q41 := (Iff.mp (Tropic.Step.inv_good q5 q11 q12 rfl true true) (Tropic.Step.of_zero q5 q12 true q40) :);
                                                                                                (@Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _)) q41 :)
                                                                                              have q44 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 3 q11 11 rfl rfl
                                                                                              have q45 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 4 q12 11 rfl rfl
                                                                                              have q46 := Tropic.Mag.ofInv _ _ _ _ q44 _ _ q45 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12) q43
                                                                                              have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q15 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q14))) _
                                                                                                (Tropic.Mag.ofUnit _ _ q15 _ q46)
                                                                                              have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q15 q11 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl)
                                                                                                (@Tropic.Mag.rightMark q5 q15 _ q11 (Tropic.Mag.rootMark q5 q15))) _ (@Tropic.Mag.plus q5 _ q15 _ (@Tropic.Mag.weak q5 _ q15 q38 q11 _ q44 _ _
                                                                                                (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 q11) q43 (@Tropic.Mag.twoMark q5 q15)) _
                                                                                                (@Tropic.Mag.weak q5 _ q15 q38 q12 _ q45 q2 _ q24 q34 q37 (@Tropic.Mag.twoMark q5 q15)))
                                                                                              have q50 := @Nat.le_of_ble_eq_true (Nat.succ 2001) 502000000 rfl
                                                                                              have q51 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Q 502000000) q6) (@Iff.refl _) (Q_gap q50)
                                                                                              have q52 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 6 (Q 502000000) 11 rfl rfl
                                                                                              have q53 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                    (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) 7 (Tropic.Step.cost q5 (Q 502000000)) 11 rfl rfl
                                                                                              have q54 := Tropic.Mag.weak _ _ _ q38 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q5 (Q 502000000)) (Tropic.Step.cmp_z _ _ _ _ q51)
                                                                                                (Tropic.Mag.twoMark q5 q15)
                                                                                              have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q15 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl)
                                                                                                (@Tropic.Mag.leftMark q5 q15 _ _ q16)) _ q54
                                                                                              have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q15 _ (@Tropic.Mag.ofOne q5 _ _ q14)) _ q55
                                                                                              have q57 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 503000000)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q2) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h =>
                                                                                                Tropic.Step.cost q5 q11) (Tropic.fork q5 6 (fun h => Q 502000000) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 502000000)) fun h =>
                                                                                                Tropic.Op.sub q5 q12 q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
                                                                                              have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q52 q51 q8 _ q56 q57
                                                                                              have q60 := fun (q1 : ¬¬Scale.Tiny accuracy q2) => have q21 := (fun (q20 : ¬¬Grow (Scale.v accuracy) 1 q2) => q1 (@Iff.mpr _ _
                                                                                                (@Iff.refl _) q20) :); have q22 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v accuracy) q6 q2) (@Iff.refl _) (Classical.byContradiction q21) :);
                                                                                                have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) _ _ q14 q22 (Tropic.Step.cmp_link _ q38 _ _ q34 q37) _
                                                                                                (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q59 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                (Tropic.Mag.joinOut _ _ _ _ q19 q49) q58 :); (Tropic.Mag.finish _ _ q59 :)
                                                                                              exact Classical.byContradiction q60)⟩,rfl,narrow⟩⟩

/-- Some grid bin with sufficient mass. -/
theorem First.band (h : d.First) (p : d.Plays) : Nonempty (Band d) := by
  by_contra no
  let f (n) := ((d.raw plus).cut (grid n)).dim
  have lf : Legal f := by unfold f; exact fun I => plot_fun fun J r x a => Plot.app (Cut.legal_dim J) (Plot.app (Plot.app (Ray.legal_cut J) (legal_auto (raw d) J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_grid J) ‹Plot x›))))
  have : G.Small (HFin bins) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      let q2 : (Hy ℝ) := hnatCast bins
                                                      have q3 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 510000000 rfl
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Q 503500000
                                                      let q7 := Tropic.Step.one q5
                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                                                      have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                      have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
                                                      have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
                                                      have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                      have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                      have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                      have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q5 q6 true q15)
                                                      let q18 := Tropic.Step.two q5
                                                      have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
                                                      have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                      have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
                                                      have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                      have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                                                      have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
                                                      have q35 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                        (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                      have q38 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 503500000)) q27 :);
                                                        (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :);
                                                        have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _
                                                        (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
                                                        ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                                        (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q29 :) :);
                                                        have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) q20 :);
                                                        have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q32) :);
                                                        have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q34 q1 q9 _ q33 q35 :); have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q5 _ _ q6 q7 _ q10 _ _
                                                        (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                        (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q37 :)
                                                      exact Classical.byContradiction q38))
  have : Scale.sum (fun _ : HFin bins => -(G.res (δ^2)⁻¹)) ≤ f bins - f 0 := by
    rw [← Legal.sum_step lf]; (suffices q0 : ∀ (i : NSA.Obj.El (HFin bins)), -Scale.res G (δ ^ 2)⁻¹ ≤ f (hval i + 1) - f (hval i) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q3 := HFin bins
                                  have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (-Scale.res G (δ ^ 2)⁻¹ :) q1
                                  have q7 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                    -Scale.res G (δ ^ 2)⁻¹ :) q6
                                  have q8 := @Scale.small_hFinite _ _ this
                                  let q9 := HFinset.univ q3
                                  have q10 := @testable_sub _ (HFinset.pred q9) (@Scale.Small.testable _ _ this)
                                  have q11 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q10
                                  have q12 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
                                  have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q9)) (fun i => -Scale.res G (δ ^ 2)⁻¹ :) q7
                                  have q23 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                  have q31 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El q3) (q16 : Plot q15) => have q19 := (fun (q17 : NSA.Obj.El q14.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q15 q17)) 1 :);
                                    have q20 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q14 :); have q22 := (fun (q21 : NSA.Obj.El q14.obj) => @hval._proof_1 bins (q15 q21) :);
                                    have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty bins) q14 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q24 q16 :);
                                    have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q15 i)) q20 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :); have q27 := (@legal_auto _ _ _ (instAllLegalEl
                                    (fixed ℕ)) 1 q14 :); have q28 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q26 q27) :); have q29 := (Plot.app (@Scale.legal_sub G q14) (Plot.app (lf q14) q28) :);
                                    have q30 := (@Plot.app _ _ _ _ _ _ _ _ (lf q14) (fun i => hval (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :); (Plot.app q29 q30 :)
                                  have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                    (fun i => f (hval i + 1) - f (hval i)) q31
                                  have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q9)) (fun i => f (hval i + 1) - f (hval i)) q32
                                  have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportCount q3 q9)
                                  have q35 := @Scale.instIsStrictOrderedRingR G
                                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q13 q33 True.intro q0))
    intro i
    have : ¬ G.res (δ^2)⁻¹ < f (hval i) - f (hval i+1) :=
      fun gap => no (grid_band (hval i) (by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val < capture from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503500000) q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin
                                                  (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bins _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                  (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin bins) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 bins i) _ q8 :);
                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℕ) (fixed ℕ) _ bins _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun
                                                  (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ (HFin bins) _ _
                                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                exact Transfer.doneClose _ _ q20); clear i gap; intro capture i); omega) gap)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.res G (δ ^ 2)⁻¹
     let q3 := f (hval i + 1) - f (hval i)
     have q4 := @Scale.instIsStrictOrderedRingR G
     let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     let q6 := Tropic.Op.sub q5 (-q2) q3
     let q7 := f (hval i) - f (hval i + 1)
     have q8 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 0 (-q2) 19 rfl rfl
     have q9 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 1 q2 19 rfl rfl
     have q10 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 2 (Tropic.Step.zero q5) 19 rfl rfl
     have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.negRow q5 q2)
     have q12 := Tropic.Op.subRow q5 (f (hval i + 1)) (f (hval i))
     have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 3 q3 19 rfl rfl
     have q14 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 4 (f (hval i)) 19 rfl rfl
     have q15 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 5 (f (hval i + 1)) 19 rfl rfl
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 6 q6 19 rfl rfl) q3 _ q13 _ _ q8 (@Tropic.Op.subRow q5 _ q3))) _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ q7 _
       (@Tropic.spot_intro q5 _ 7 q7 19 rfl rfl) _ _ q15 _ _ q14 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 19 rfl rfl) q2 _ q9 q7 _ (@Tropic.spot_intro q5 _ 7 q7 19 rfl rfl)
       (@Tropic.Op.subRow q5 q7 q2)))
     have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q21 := fun (q19 : ¬Tropic.Op.le q5 q7 q2) => Iff.mp (@Iff.refl _) this (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q2 q7) q19)
     have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q7 q2)) (Tropic.Op.leSub q5 q7 q2) (Classical.byContradiction q21)
     have q23 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4
       (fun h => f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) 8 (Tropic.Op.sub q5 q7 q2) 19 rfl rfl
     have q24 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
     have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q22)
     have q29 := fun (q1 : ¬-q2 ≤ q3) => have q27 := (fun (q26 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) q26) :);
       (Tropic.Lin.finish q5 ({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => -q2) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
          f (hval i)) fun h => f (hval i + 1)) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q7) fun h => Tropic.Op.sub q5 q7 q2))) }) true q6 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl)
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q25) 0
          (@Tropic.checked q5 _ _ 19 rfl rfl) q27 :)
     exact Classical.byContradiction q29)
  rw [Scale.sum_const] at this
  unfold f at this
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 510000000 rfl
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 503500000
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q6) (@Iff.refl _) (Q_gap q2)
   have q8 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := catchMax⁻¹
   let q10 := Scale.R.val (Scale.res G q9)
   let q11 := q9 - q10
   let q12 := Cut.dim (Ray.cut (raw d) (hintCast (grid 0)))
   let q13 := Cut.dim (Ray.cut (raw d) (hintCast (grid bins)))
   let q14 := Scale.R.val q12 - Scale.R.val q13
   let q15 := Tropic.Op.sub q4 q10 q14
   let q16 := Tropic.Op.sub q4 q14 q10
   let q17 := Q 502000000
   let q18 : (Hy ℝ) := hnatCast (hcard (HFin bins))
   let q19 := Scale.R.val (Scale.res G q18)
   let q20 := δ ^ 2
   let q21 := q20⁻¹
   let q22 := Scale.R.val (Scale.res G q21)
   let q23 := -q22
   let q24 := q19 * Scale.R.val (-Scale.res G q21)
   let q25 := q18 - q19
   let q26 := q21 - q22
   have q27 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 0 q6 31 rfl rfl
   have q28 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 1 (Q 510000000) 31 rfl rfl
   let q29 := Tropic.Step.two q4
   have q30 := @Iff.mp _ (¬Tropic.Cmp q4 q29 (Q 510000000) q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q31 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q27 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ q29 _ (@Tropic.Mag.rootMark q4 _))
   have q32 := Tropic.checked q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                      q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) 31 rfl rfl
   have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q30 q8 _ q31 q32
   let q36 := Tropic.Step.zero q4
   have q40 := fun (q35 : Tropic.Good q4 false false q17) => have q37 := (Iff.mpr (Tropic.Step.inv_good q4 q17 q9 rfl false false) q35 :); have q38 := (Iff.mp (Tropic.Step.inv_good q4 q17 q9 rfl true true)
     (Tropic.Step.of_zero q4 q9 true q37) :); (@Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q36 q17) (@And.left _ _ (@Q_large _)) q38 :)
   have q41 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 6 q17 31 rfl rfl
   have q42 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 5 q9 31 rfl rfl
   have q43 := Tropic.Mag.ofInv _ _ _ _ q41 _ _ q42 (@Eq.refl (Hy ℝ) q9) q40
   let q44 := Tropic.Mag.join q4 q29 (Scale.v G)
   have q45 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q43)
   have q46 := Tropic.Mag.strong _ _ q44 _ _ _ q27 _ _ q41 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q27)) 2) _ (Tropic.Mag.plus _ _ _ _ q45 _ q46)
   have q50 := fun (q34 : ¬Tropic.Cmp q4 (Scale.v G) q9 q6) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q4 _ 5 q9 31 rfl rfl) q34 q8 _ q47 (@Tropic.checked q4 _ _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q48) :)
   have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q50)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q11) (@Iff.refl _) q51
   let q54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q55
   let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55)
   have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := Tropic.X.NF.sub _ q36 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.negRow q4 q22) rfl (Tropic.X.NF.atom q4 q22) q58
   have q60 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q55
   have q61 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 q60
   have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q61 rfl
   have q63 := Tropic.X.NF.mul q4 q19 q23 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q54) q56 q57 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q4 q19) q59 q62
   let q66 := Tropic.Mag.join q4 q29 q17
   let q67 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q66 q5) (Scale.v G)
   have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q67)
   have q69 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q27 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) q68
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q30 q8 _ q69 q32
   have q71 := @Nat.le_of_ble_eq_true (Nat.succ 502000000) 503500000 rfl
   have q72 := @Iff.mp _ (¬Tropic.Cmp q4 q17 q5 q6) (@Iff.refl _) (Q_gap q71)
   have q73 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q67 _ _ (Tropic.Mag.rootMark q4 q67))
   have q74 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 8 q5 31 rfl rfl
   have q75 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 17 (Tropic.Step.cost q4 q5) 31 rfl rfl
   have q76 := Tropic.Mag.weak _ _ _ q29 _ _ q74 _ _ q75 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.leftMark _ _ _ _ q73)
   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q67 q5 _ (@Tropic.spot_intro q4 _ 17 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q67 q66 q5 (@Tropic.Mag.leftMark q4 q67 _ _ (Tropic.Mag.rootMark q4 q67)))) _ q76
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q67 _ (@Tropic.Mag.ofOne q4 _ _ q27)) _ q77
   have q79 := Tropic.checked q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                      q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 8))))))) 31 rfl rfl
   have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q74 q72 q8 _ q78 q79
   have q81 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q80) (@Tropic.Mag.forceOut q4 _ q67 q5 q6 _ q27 _ _ q28 q7 q8 _ q69 q32)
   have q83 := Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q4 _ q5 _ q74 q5 _ q74 q20 _ (@Tropic.spot_intro q4 _ 12 q20 31 rfl rfl) (@Tropic.Op.powTwo q4 q5) (@Tropic.Step.prod_nz q4 q5 q5 q20 (@Tropic.Op.powTwo q4 q5)
     (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q72)))
   have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q44 _ (@Tropic.Mag.ofUnit q4 _ q44 _ (@Tropic.Mag.ofOne q4 _ _ q27)) 3) _ (Tropic.Mag.ofUnit _ _ q44 _ q83)
   have q85 := Tropic.Step.prod_nz q4 q5 q5 q20 (Tropic.Op.powTwo q4 q5) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q72)
   have q86 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 12 q20 31 rfl rfl
   have q87 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                         q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 13 q21 31 rfl rfl
   have q88 := Tropic.Mag.ofInv _ _ _ _ q86 _ _ q87 (@Eq.refl (Hy ℝ) q21) q85
   have q89 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q88)
   have q90 := Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.times q4 _ q44 _ (@Tropic.Mag.strong q4 _ q44 q17 q6 _ q27 q5 _ q74 q72 q8) 2)
   have q93 := fun (q82 : ¬Tropic.Cmp q4 (Scale.v G) q21 q6) => have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q4 _ 13 q21 31 rfl rfl) q82 q8 _ (Tropic.Mag.plus _ _ _ _ q84 _ q90)
     (@Tropic.checked q4 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q91) :)
   have q94 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q93)
   have q95 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q26) (@Iff.refl _) q94
   have q99 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q29 q5) (Scale.v G))
   have q100 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q27 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q99)
   have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q30 q8 _ q100 q32
   have q102 := Tropic.Mag.joinOut _ _ _ _ q101 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q27 _ _ q28 q7 q8 _ q100 q32)
   have q105 := fun (q103 : Tropic.Good q4 false false q21) => Tropic.Step.prod_nz q4 q5 q5 q20 (Tropic.Op.powTwo q4 q5) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q72) (@Iff.mp _ _
     (Tropic.Step.inv_good q4 q20 q21 rfl false false) q103)
   have q107 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q29 q5) (Scale.v G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q27))
   have q108 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q29 q5) (Scale.v G)) _ (@Tropic.Mag.ofMul q4 _ q5 _ q74 q5 _ q74 q20 _ q86 (Tropic.Op.powTwo q4 q5) q85)
   have q109 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q29 q5) (Scale.v G)) _ q88
   have q110 := Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109)
   have q111 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ q75 (@Tropic.Mag.rightMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99))) 2
   have q112 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q4 _ _ q29 q5 _ q74 _ _ q75 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q72) (@Tropic.Mag.leftMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99))) 2
   have q117 := fun (q98 : Tropic.Promo q4 true q21 q26) => have q106 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98) q105 :); have q113 := (Tropic.Mag.plus _ _ _ _ q112 _ (@Tropic.Mag.weak q4 _ _ q29 q21 _ q87 q26 _
     (@Tropic.spot_intro q4 _ 19 q26 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q98) q105 (@Tropic.Mag.leftMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99))) :); have q114 := (Tropic.Mag.plus _ _ _ _ q110 _
     (Tropic.Mag.plus _ _ _ _ q111 _ q113) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 19 q26 31 rfl rfl) _ _ q27 q95 q106 _ q114 (@Tropic.checked q4 _ _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q115) :)
   let q118 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   let q119 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q56 q118
   have q120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q118
   have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q58 q120
   have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q21 q22) (Tropic.X.NF.atom q4 q21) (Tropic.X.NF.atom q4 q22) q121
   have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q58 q124 q123
   have q126 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q21 true q26 q119 q122 q117) q125
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q130 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q58 q129
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := Tropic.Step.square q4 q5 q20 (Tropic.Op.powTwo q4 q5)
   have q134 := Iff.mpr (Tropic.Step.inv_good q4 q20 q21 rfl true false) q133
   have q137 := fun (q97 : ¬Tropic.Promo q4 true q21 q22) => have q128 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q4 q21 _ q22 _ (Tropic.X.NF.atom q4 q22) q97) q127 :); have q132 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q128 q126 q130) (Tropic.X.NF.atom q4 q21) q131 :); have q135 := (Iff.mp (Tropic.Step.inv_good q4 q20 q21 rfl false false) (Tropic.Step.sign_zero _ _ q134 q132) :);
     (Tropic.Step.prod_nz q4 q5 q5 q20 (Tropic.Op.powTwo q4 q5) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Step.cmp_z _ _ _ _ q72) q135 :)
   have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q27)) _ (@Tropic.Mag.marked q4 _ _ q5 _ q75 (@Tropic.Mag.rightMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99)))
   let q146 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast bins) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q150 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q150
   have q152 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q149 q151
   have q153 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q18 (hnatCast bins)) (Tropic.X.NF.atom q4 q18) (Tropic.X.NF.atom q4 (hnatCast bins)) q152
   have q154 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q18 _) (@card_fin_cast _))
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q149 q155 q123
   have q157 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q153 q154) q156
   have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast bins) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q160 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q158 q159
   have q161 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast bins) q5) (Tropic.X.NF.atom q4 (hnatCast bins)) (Tropic.X.NF.atom q4 q5) q160
   have q162 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) (@QN_cast _))
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast bins) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q158 q163 q123
   have q165 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q161 q162) q164
   have q166 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q146)
   have q167 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q163 q166
   have q168 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q146) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q169 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q167 q168
   have q170 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q171 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q158 q170
   have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := fun (q139 : ¬Tropic.Cmp q4 (Scale.v G) q18 q6) => have q145 := (fun (q140 : Tropic.Cmp q4 q29 q18 q5) => have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ q29 q5 _ q74 _ _ q75 (Tropic.Step.cost_lb q4 q5)
     (Tropic.Step.cmp_z _ _ _ _ q72) (@Tropic.Mag.leftMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99))) _ (@Tropic.Mag.weak q4 _ _ q29 q18 _ (@Tropic.spot_intro q4 _ 16 q18 31 rfl rfl) q5 _ q74 q140
     (@Tropic.Step.cmp_z q4 _ q18 q6 q139) (@Tropic.Mag.leftMark q4 _ q29 q5 (@Tropic.Mag.leftMark q4 _ _ _ q99))) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q4 _ 16 q18 31 rfl rfl) q139 q8 _
     (Tropic.Mag.plus _ _ _ _ q141 _ q142) (@Tropic.checked q4 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q143) :) :); have q147 := (Tropic.X.D.small q4 true q18 true q5 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q146) (Tropic.X.NF.atom q4 q5) q145 :); have q172 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q147 q148) (Tropic.X.D.plus _ _ _ _ _ _ q157 q165 q169) q171 :);
     have q174 := (Tropic.X.D.doneNeg _ _ _ _ _ q172 (Tropic.X.NF.atom q4 q18) q173 :); have q175 := (Tropic.Step.sign_zero q4 q18 (trop_hnatCast (hcard (HFin bins))) q174 :); (Tropic.Step.cmp_z _ _ _ _ q139 q175 :)
   have q177 := Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q176)
   have q178 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q25) (@Iff.refl _) q177
   have q181 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q66 q17 _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q66 q29 q17 (@Tropic.Mag.rootMark q4 q66))) _ (@Tropic.Mag.weak q4 _ q66 q29 q17 _ q41 _ _
     (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Step.cost_lb q4 q17) q40 (@Tropic.Mag.leftMark q4 q66 q29 q17 (@Tropic.Mag.rootMark q4 q66)))
   have q182 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q66 _ (@Tropic.Mag.ofOne q4 _ _ q27)) _ q181
   have q183 := @Iff.mp _ (¬Tropic.Cmp q4 q29 q17 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q184 := Tropic.checked q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                       q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))))))) 31 rfl rfl
   have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q41 q183 q8 _ q182 q184
   have q188 := Tropic.Op.subRow q4 q24 (Scale.R.val q13 - Scale.R.val q12)
   have q189 := Tropic.Op.subRow q4 (Scale.R.val q13) (Scale.R.val q12)
   have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q192 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q190 q191
   have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ q189 (Tropic.X.NF.atom q4 (Scale.R.val q13)) (Tropic.X.NF.atom q4 (Scale.R.val q12)) q192
   have q194 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q57
   have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q195 q196 q123
   have q198 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q197 q194
   have q199 := @Iff.mp (Scale.R.val (Scale.res G q18 * -Scale.res G q21) ≤ Scale.R.val (q13 - q12)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q24 (Scale.R.val q13 - Scale.R.val q12))) (@Tropic.Op.leSub q4 q24 _) (@Iff.mp _ _
     (@RTrop.le G _ _) this)
   have q200 := Tropic.X.D.good _ _ q16 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q188 q63 q193 q198) q199
   have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q201 q197 q123
   have q208 := fun (q206 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q36 q17) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q17 q9 rfl true true)
     (@Tropic.Step.of_zero q4 q9 _ q206))
   have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q67 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q27))) _ (@Tropic.Mag.ofUnit q4 _ q67 _ q43)
   have q214 := fun (q205 : Tropic.Promo q4 true q9 q11) => have q209 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q205) q208 :); have q211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q67 q17 _
     (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q67 q29 q17 q73)) _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.weak q4 _ q67 q29 q17 _ q41 _ _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Step.cost_lb q4 q17) q40
     (Tropic.Mag.leftMark _ _ _ _ q73)) _ (@Tropic.Mag.weak q4 _ q67 q29 q9 _ q42 q11 _ (@Tropic.spot_intro q4 _ 2 q11 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q205) q208 (Tropic.Mag.leftMark _ _ _ _ q73))) :);
     have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 q11 31 rfl rfl) _ _ q27 q52 q209 _ (Tropic.Mag.plus _ _ _ _ q210 _ q211) (@Tropic.checked q4 _ _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q212) :)
   let q215 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q216 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q215)
   have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q215)
   have q219 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q217 q218
   have q220 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q9 q10) (Tropic.X.NF.atom q4 q9) (Tropic.X.NF.atom q4 q10) q219
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q217 q221 q123
   have q223 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q9 true q11 q216 q220 q214) q222
   have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q215)
   have q227 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q217 q226
   have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q233 := fun (q204 : ¬Tropic.Promo q4 true q9 q10) => have q224 := (Tropic.X.D.lack q4 q9 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q10) q204 :); have q228 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q224 q225) q223 q227 :); have q230 := (Tropic.X.D.doneNeg _ _ _ _ _ q228
     (Tropic.X.NF.atom q4 q9) q229 :); have q231 := (Iff.mp (Tropic.Step.inv_good q4 q17 q9 rfl true true) q230 :); (@Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q36 q17) (@And.left _ _ (@Q_large _)) q231 :)
   have q235 := fun (q203 : ¬Tropic.Good q4 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q233) (Tropic.Step.sign_cover _ _ q203)
   have q236 := Tropic.X.D.good _ _ q16 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (Tropic.X.NF.atom q4 q10) (Classical.byContradiction q235)
   have q237 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q238 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
   have q239 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q237 q238
   have q240 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q200 q202) q236 q239
   have q241 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q242 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q201 q241
   have q243 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
   have q244 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q242 q243
   have q245 := Tropic.Op.subRow q4 (Scale.R.val q12) (Scale.R.val q13)
   have q246 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q247 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q195 q246
   have q248 := Tropic.X.NF.sub _ _ _ _ _ _ _ q245 (Tropic.X.NF.atom q4 (Scale.R.val q12)) (Tropic.X.NF.atom q4 (Scale.R.val q13)) q247
   have q249 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4)))))
   have q250 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q217 q249
   have q251 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q14 q10) q248 (Tropic.X.NF.atom q4 q10) q250
   have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q252 q190 q123
   have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q225 q253 q123
   let q257 := Scale.R.val (q12 - q13)
   have q259 := fun (q186 : ¬Tropic.Cmp q4 q29 q16 q24) => have q187 := (Tropic.X.D.small q4 true q16 false q24 q57 q63 q186 :); have q255 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q187 q240 q244) q251 q254 :);
     have q256 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q14 q10) q255 :); (@Iff.mp (q10 < q257) _ (Tropic.Op.ltNot q4 q10 q14) (@Iff.mp _ _ (@RTrop.lt G _ _) (@grid_drop G qi1 κ C E d h p)) q256 :)
   have q261 := Iff.mp (@RTrop.lt G _ _) (@grid_drop _ qi1 _ _ _ _ h p)
   have q264 := fun (q260 : Tropic.Good q4 false false q16) => have q262 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q14 q10) (Tropic.Step.of_zero _ _ true q260) :);
     (@Iff.mp (q10 < q257) _ (Tropic.Op.ltNot q4 q10 q14) q261 q262 :)
   have q265 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q259) q264
   have q266 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                          q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 9 q19 31 rfl rfl
   have q267 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                          q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 10 q23 31 rfl rfl
   have q268 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                          q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 11 q24 31 rfl rfl
   have q269 := Tropic.Mag.ofMul _ _ _ _ q266 _ _ q267 _ _ q268 (@Eq.refl (Hy ℝ) q24) q265
   have q270 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q269) _ (@Tropic.Mag.ofUnit q4 _ q66 _ q83)
   have q271 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q66 _ (@Tropic.Mag.ofOne q4 _ _ q27)) _ q270
   have q272 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q66 _ q43) _ (@Tropic.Mag.marked q4 _ q66 q17 _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q66 q29 q17 (@Tropic.Mag.rootMark q4 q66)))
   have q273 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q66 _ (Tropic.Mag.negUnit _ _ _ q88)) _ q272
   have q278 := fun (q274 : ¬Tropic.Cmp q4 q29 q23 q22) => have q275 := (Tropic.X.D.small q4 false q23 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q55) (Tropic.X.NF.atom q4 q22) q274 :);
     have q276 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q275 q127) q59 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q259) q264 (Tropic.Step.prod_right q4 q19 q23 q24 rfl q276) :)
   have q281 := fun (q279 : Tropic.Good q4 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q259) q264 (Tropic.Step.prod_right q4 q19 q23 q24 rfl q279)
   have q282 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q66)
   have q283 := Tropic.Mag.weak _ _ _ _ _ _ q267 _ _ (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl) (Classical.byContradiction q278) q281 q282
   have q284 := Tropic.Mag.plus _ _ _ _ q283 _ (@Tropic.Mag.weak q4 _ q66 q29 q9 _ q42 q10 _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) (@Tropic.Step.promo_cmp q4 q9 q10 _ (Classical.byContradiction q233)) q208 q282)
   have q285 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q66 q29 q17 _ q41 _ _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Step.cost_lb q4 q17) q40 (@Tropic.Mag.leftMark q4 q66 q29 q17 (@Tropic.Mag.rootMark q4 q66))) _ q284
   have q288 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q18 _) (@card_fin_cast _))
   have q289 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) (@QN_cast _))
   have q290 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q146)
   have q291 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q149 q290
   have q292 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q146) q150
   have q293 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q291 q292
   have q294 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q153 q288) (Tropic.X.D.good _ _ q5 _ _ _ q161 q289) q293
   have q296 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q173 q290
   have q300 := fun (q287 : ¬Tropic.Cmp q4 q29 q5 q18) => have q295 := (Tropic.X.D.small q4 true q5 true q18 q150 (Tropic.X.NF.atom q4 q18) q287 :); have q297 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q295 q155) q294 q296 :); have q298 := (Tropic.X.D.doneNeg _ _ _ _ _ q297 (Tropic.X.NF.atom q4 q5) q158 :);
     (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q36 q5) (@And.left _ _ (@Q_large _)) q298 :)
   have q304 := fun (q286 : ¬Tropic.Cmp q4 q29 q18 q5) => have q301 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q4 _ q18 _ _ _ (@Tropic.X.D.negate q4 _ q18 _ _ (@Tropic.X.D.small q4 _ q18 _ q5 _ (Tropic.X.NF.atom q4 q5) q286) q148)
     (Tropic.X.D.plus _ _ _ _ _ _ q157 q165 q169) q171) (Tropic.X.NF.atom q4 q18) q173 :); have q302 := (Tropic.Step.sign_zero q4 q18 (trop_hnatCast (hcard (HFin bins))) q301 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q300) (Tropic.Step.cmp_z _ _ _ _ q72) q302 :)
   have q305 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q300) (Tropic.Step.cmp_z _ _ _ _ q72)
   have q306 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 16 q18 31 rfl rfl) _ _ q74 (Classical.byContradiction q304) q305 q282
   have q312 := fun (q310 : ¬Tropic.Good q4 true false q16) => @Iff.mp (q10 < q257) _ (Tropic.Op.ltNot q4 q10 q14) q261 (@Iff.mpr _ _ (Tropic.Op.leSub q4 q14 q10) (@Tropic.Step.sign_cover q4 q16 q310))
   have q313 := Tropic.X.D.good _ _ q10 _ _ _ q251 (Classical.byContradiction q312)
   have q314 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q4 _ q10 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q188 q63 q193 q198) q199) q202
   have q315 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q316 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q55))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
   have q317 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q315 q253 q316
   have q318 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q319 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q201 q318
   have q323 := fun (q308 : ¬Tropic.Cmp q4 q29 q10 q24) => have q309 := (Tropic.X.D.small q4 true q10 false q24 q57 q63 q308 :); have q320 := (Tropic.X.D.plus _ _ _ _ _ _ q309 (Tropic.X.D.plus _ _ _ _ _ _ q314 q313 q317) q319 :);
     have q321 := (Tropic.X.D.doneNeg _ _ _ _ _ q320 (Tropic.X.NF.atom q4 q10) q217 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q233) q321 :)
   have q324 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q233)
   have q325 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) _ _ q268 (Classical.byContradiction q323) (Tropic.Step.cmp_link _ q29 _ _ q324 q208) q282
   have q328 := fun (q326 : Tropic.Good q4 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q259) q264 (Tropic.Step.prod_left q4 q19 q23 q24 rfl q326)
   have q336 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q337 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q150
   have q338 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q336 q337
   have q339 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q18 q19) (Tropic.X.NF.atom q4 q18) (Tropic.X.NF.atom q4 q19) q338
   have q341 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q54)
   have q342 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q173 q341
   have q347 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q67 _ (Tropic.Mag.negUnit _ _ _ q88)) _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.ofUnit q4 _ q67 _ q43) _ (@Tropic.Mag.marked q4 _ q67 q17 _
     (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q67 q29 q17 q73)))
   have q348 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.ofUnit q4 _ q67 _ (@Tropic.Mag.ofOne q4 _ _ q27)) _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.ofUnit q4 _ q67 _ q269) _
     (@Tropic.Mag.ofUnit q4 _ q67 _ q83))) _ q347
   have q349 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q67 q29 q17 _ q41 _ _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Step.cost_lb q4 q17) q40 (Tropic.Mag.leftMark _ _ _ _ q73)) _ (@Tropic.Mag.plus q4 _ q67 _
     (@Tropic.Mag.times q4 _ q67 _ (@Tropic.Mag.strong q4 _ q67 q17 q6 _ q27 q5 _ q74 q72 q8) 2) _ (@Tropic.Mag.weak q4 _ q67 q29 q23 _ q267 q22 _ (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl) (Classical.byContradiction q278) q281
     (Tropic.Mag.leftMark _ _ _ _ q73)))
   have q356 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q56
   have q357 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q131 q356
   have q363 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q278) q281
   have q364 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q67 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q27))) 2
   have q365 := Tropic.Mag.plus _ _ _ _ q364 _ (@Tropic.Mag.ofUnit q4 _ q67 _ q269)
   have q366 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q67 _ q19 _ q266 q6 _ q27 (@Tropic.X.G.upper q4 _ q19 (@XRTrop.val G _) rfl) q328 q68) _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.ofUnit q4 _ q67 _ q43) _
     (@Tropic.Mag.marked q4 _ q67 q17 _ (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q4 q67 q29 q17 q73)))
   have q372 := fun (q65 : ¬Tropic.Good q4 true true q19) => have q354 := (fun (q138 : Tropic.Cmp q4 q29 q22 q21) => have q307 := (Tropic.Mag.plus _ _ _ _ q306 _ (@Tropic.Mag.weak q4 _ q66 q29 q22 _
     (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl) q21 _ q87 q138 (@Tropic.Step.cmp_link q4 q29 q23 q22 (Classical.byContradiction q278) q281) q282) :); have q334 := (fun (q180 : Tropic.Cmp q4 q29 q19 q18) =>
     have q329 := (Tropic.Mag.weak _ _ _ _ _ _ q266 _ _ (@Tropic.spot_intro q4 _ 16 q18 31 rfl rfl) q180 q328 q282 :); have q330 := (Tropic.Mag.plus _ _ _ _ q307 _ (Tropic.Mag.plus _ _ _ _ q325 _ q329) :);
     have q331 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q271 _ q273) _ (Tropic.Mag.plus _ _ _ _ q285 _ q330) :); have q332 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q74 q72 q8 _ q331 (@Tropic.checked q4 _ _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q332) :) :); have q335 := (Tropic.X.D.small q4 true q19 true q18 q150 (Tropic.X.NF.atom q4 q18) q334 :); have q345 := (fun (q179 : ¬Tropic.Promo q4 false q19 q25) =>
     have q340 := (Tropic.X.D.lack q4 q19 false q25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q150 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q54)) q339 q179 :); have q343 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q335 q155) q340 q342 :); have q344 := (Tropic.X.D.doneNeg _ _ _ _ _ q343 (Tropic.X.NF.atom q4 q19) q336 :); (q65 q344 :) :); have q346 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q345) :);
     have q350 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.weak q4 _ q67 q29 q9 _ q42 q10 _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) q324 q208 (Tropic.Mag.leftMark _ _ _ _ q73)) _
     (@Tropic.Mag.weak q4 _ q67 q29 q22 _ (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl) q21 _ q87 q138 (@Tropic.Step.cmp_link q4 q29 q23 q22 (Classical.byContradiction q278) q281) (Tropic.Mag.leftMark _ _ _ _ q73))) _
     (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.weak q4 _ q67 q29 q10 _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) q24 _ q268 (Classical.byContradiction q323) (Tropic.Step.cmp_link _ q29 _ _ q324 q208) (Tropic.Mag.leftMark _ _ _ _ q73)) _
     (@Tropic.Mag.weak q4 _ q67 q29 q19 _ q266 q25 _ (@Tropic.spot_intro q4 _ 18 q25 31 rfl rfl) q346 q328 (Tropic.Mag.leftMark _ _ _ _ q73))) :); have q351 := (Tropic.Mag.plus _ _ _ _ q348 _ (Tropic.Mag.plus _ _ _ _ q349 _ q350) :);
     have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 18 q25 31 rfl rfl) _ _ q27 q178 (Tropic.Step.cmp_link _ q29 _ _ q346 q328) _ q351 (@Tropic.checked q4 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q81 q352) :) :); have q355 := (Tropic.X.D.small q4 true q22 true q21 q118 (Tropic.X.NF.atom q4 q21) q354 :); have q361 := (fun (q96 : ¬Tropic.Promo q4 false q22 q26) =>
     have q358 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q355 q124) (Tropic.X.D.lack _ _ _ _ _ q122 q96) q357 :); have q359 := (Tropic.X.D.doneNeg _ _ _ _ _ q358 (Tropic.X.NF.atom q4 q22) q58 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q137) q359 :) :); have q362 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q361) :); have q367 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 _ q67 q29 q9 _ q42 q10 _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) q324 q208 (Tropic.Mag.leftMark _ _ _ _ q73)) _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.weak q4 _ q67 q29 q22 _
     (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl) q26 _ (@Tropic.spot_intro q4 _ 19 q26 31 rfl rfl) q362 q363 (Tropic.Mag.leftMark _ _ _ _ q73)) _ (@Tropic.Mag.weak q4 _ q67 q29 q10 _ (@Tropic.spot_intro q4 _ 15 q10 31 rfl rfl) q24 _ q268
     (Classical.byContradiction q323) (Tropic.Step.cmp_link _ q29 _ _ q324 q208) (Tropic.Mag.leftMark _ _ _ _ q73))) :); have q368 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q67 _ (@Tropic.Mag.weak q4 _ q67 q29 q17 _ q41 _ _
     (@Tropic.spot_intro q4 _ 7 _ 31 rfl rfl) (@Tropic.Step.cost_lb q4 q17) q40 (Tropic.Mag.leftMark _ _ _ _ q73)) _ (@Tropic.Mag.weak q4 _ q67 q29 q23 _ q267 q22 _ (@Tropic.spot_intro q4 _ 14 q22 31 rfl rfl)
     (Classical.byContradiction q278) q281 (Tropic.Mag.leftMark _ _ _ _ q73))) _ q367 :); have q369 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q365 _ q366) _ q368 :); have q370 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 19 q26 31 rfl rfl) _ _ q27 q95 (Tropic.Step.cmp_link _ q29 _ _ q362 q363) _ q369 (@Tropic.checked q4 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q370) :)
   have q375 := fun (q373 : ¬Tropic.Good q4 true false q22) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q137) (Tropic.Step.sign_cover _ _ q373)
   have q376 := Tropic.X.D.good q4 true q23 false q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q55) (Tropic.X.NF.atom q4 q22) (Classical.byContradiction q375)
   have q377 := Tropic.Step.prod_sign q4 q19 q23 q24 rfl true true (Classical.byContradiction q372) (Tropic.X.D.doneNeg _ _ _ _ _ q376 q59 q127)
   have q378 := fun (q64 : Tropic.Promo q4 false q16 q24) => Tropic.Step.promo_sign _ _ _ _ q64 q377
   have q379 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4)))))
   have q380 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q201 q379
   have q381 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q4 q16 false q24 q57 q63 q378) (Tropic.X.D.negate _ _ _ _ _ q200 q202) q380
   have q384 := fun (q382 : ¬Tropic.Good q4 true false q9) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q36 q17) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q17 q9 rfl true true)
     (@Tropic.Step.sign_cover q4 q9 q382))
   have q385 := Tropic.X.D.good _ _ q16 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q215) (Tropic.X.NF.atom q4 q9) (Classical.byContradiction q384)
   have q387 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q388 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q221 q387
   have q389 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q13)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val q12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q393 := fun (q53 : ¬Tropic.Promo q4 true q16 q11) => have q386 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q220 q53) q222 :); have q390 := (Tropic.X.D.plus _ _ _ _ _ _ q381
     (Tropic.X.D.plus _ _ _ _ _ _ q385 q386 q388) q389 :); have q391 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q14 q10) (Tropic.X.D.doneNeg _ _ _ _ _ q390 q251 q254) :);
     (@Iff.mp (q10 < q257) _ (Tropic.Op.ltNot q4 q10 q14) (@Iff.mp _ _ (@RTrop.lt G _ _) (@grid_drop G qi1 κ C E d h p)) q391 :)
   have q394 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q393)
   have q395 := Tropic.X.G.sub _ _ _ q14 _ (XRTrop.val G (Scale.res G q9)) (XRTrop.val G (q12 - q13)) (Tropic.Op.subRow q4 q10 q14)
   have q397 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q253 q387
   have q398 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q10 q14) (Tropic.X.NF.atom q4 q10) q248 q397
   have q403 := fun (q396 : ¬Tropic.Cmp q4 q29 q16 q15) => have q399 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q398 q396) q254 :); have q400 := (Tropic.Step.of_zero _ _ true
     (Tropic.X.D.donePos _ _ _ _ q399 q251) :); have q401 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q14 q10) q400 :); (@Iff.mp (q10 < q257) _ (Tropic.Op.ltNot q4 q10 q14) q261 q401 :)
   have q404 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q403) q264
   have q405 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q44)
   have q406 := Tropic.spot_intro q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                          q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) 3 q15 31 rfl rfl
   have q407 := Tropic.X.G.lower _ _ _ q395 rfl q404
   have q408 := Tropic.Mag.weak q4 ({ base := 31, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q15) fun h =>
                                        q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q9) fun h => q17) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q17) (Tropic.fork q4 8 (fun h => q5) fun h => q19)))) (Tropic.fork q4 14
     (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q23) fun h => q24) (Tropic.fork q4 12 (fun h => q20) (Tropic.fork q4 13 (fun h => q21) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q10) fun h => q18)
     (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 18 (fun h => q25) fun h => q26)))) }) q44 (Scale.v G) q6 (Tropic.Pack.spot (Nat.pow 31 0)) q27 q15 (Tropic.Pack.spot (Nat.pow 31 3)) q406 q407 q8 q405
   have q410 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q217 q197 q123
   have q413 := fun (q409 : ¬Tropic.Cmp q4 q29 q15 q16) => have q411 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q251 q409) q410 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q403) q264 (Tropic.X.D.donePos _ _ _ _ q411 q398) :)
   have q414 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q44)
   have q415 := Tropic.Mag.weak _ _ _ _ _ _ q406 _ _ (@Tropic.spot_intro q4 _ 4 q16 31 rfl rfl) (Classical.byContradiction q413) q404 q414
   have q416 := Tropic.Mag.plus _ _ _ _ q415 _ (@Tropic.Mag.weak q4 _ q44 q29 q16 _ (@Tropic.spot_intro q4 _ 4 q16 31 rfl rfl) q11 _ (@Tropic.spot_intro q4 _ 2 q11 31 rfl rfl) q394 q264 q414)
   have q417 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 q11 31 rfl rfl) _ _ q27 q52 (Tropic.Step.cmp_link _ q29 _ _ q394 q264) _ (Tropic.Mag.plus _ _ _ _ q408 _ q416) (@Tropic.checked q4 _ _ 31 rfl rfl)
   have q418 := Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q417)
   exact Classical.byContradiction (fun (q1 : ¬False) => q418))

theorem Band.thick (b : Band d) :
    b.slice.tray.share⁻¹ ≼ₐ[dGoal G] 1 := by
  rw [b.slice.share]; exact b.wide

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
