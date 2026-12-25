-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Tiny
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Rounding for thermal packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Filter Topology

universe u
variable (p : Param)

def δ : ℝ := 1 / p.P ^ 3000

lemma δ_pos : 0 < δ p := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast p.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             let q3 : ℝ := Nat.cast (Param.r p)
                             have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
                             have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q4
                             have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q5
                             have q7 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q6
                             have q8 := HeckeWeil.Money.Translate.yes _ _ q7 (Param.r_eq p)
                             have q9 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q8)
                             let q11 := (q3 ^ 100) ^ 3000
                             have q15 := fun (q10 : q11 ≤ 0) => have q14 := (fun (q12 : 0 < q3 ^ 100) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 3000 q12) q10 :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                             have q20 := fun (q16 : q11⁻¹ ≤ 0) => have q19 := (fun (q17 : 0 < q11) => have q18 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q17 :); (HeckeWeil.Money.absurdLt _ _ q18 q16 :) :);
                               (HeckeWeil.Money.refuteLt _ _ q19 :)
                             have q21 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
                             have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                             have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                             have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q23
                             have q25 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q24 (HeckeWeil.Money.NormLemma.qp_nat 2999)
                             have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.rpnat (q3 ^ 100) 2999)
                             have q27 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000) q26
                             have q28 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q27)
                             have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                             have q30 := HeckeWeil.Money.Translate.r_lt _ (δ p) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q21 q29)
                             have q34 := fun (q1 : ¬0 < δ p) => have q31 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q30 q1) :); have q32 := (HeckeWeil.Money.protectCut _ q15 (HeckeWeil.Money.protectCut _ q20 q31) :);
                               (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 q9) q32 :)
                             exact Classical.byContradiction q34)

lemma hasGrid :
    ∃ g : Levels, g.lo = -(2*p.P) ∧ g.hi = 2*p.P ∧ g.mesh ≤ δ p / 2 :=
  Levels.exists_fine (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := 2 * Param.P p
                          have q4 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r p))
                          have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q4 (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have q6 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r p)) 99
                          have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r p)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100)
                            (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
                          have q8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q7
                          have q9 := HeckeWeil.Money.Translate.r_le (-q3) q3 _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q8) q8
                          have q13 := fun (q1 : ¬-q3 ≤ q3) => have q10 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q9 q1) :); have q11 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn _ _
                            (@HeckeWeil.Money.DB.scaleSame 1 0 _) (@HeckeWeil.Money.DB.evenNN _ 50)) q10 :); (HeckeWeil.Money.badPair _ _ q11 (@HeckeWeil.Money.DB.negGe _ (@HeckeWeil.Money.DB.Same.nn _ _
                            (@HeckeWeil.Money.DB.scaleSame 1 0 _) (@HeckeWeil.Money.DB.evenNN _ 50))) :)
                          exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     have q3 := HeckeWeil.Money.DB.rpPos _ (Nat.cast p.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                     let q4 : ℝ := Nat.cast (Param.r p)
                                                                     have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
                                                                     have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q5
                                                                     have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q6
                                                                     have q8 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q7
                                                                     have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (Param.r_eq p)
                                                                     have q10 := HeckeWeil.Money.stepTL _ _ _ q3 (HeckeWeil.Money.flipEq _ _ q9)
                                                                     let q12 := (q4 ^ 100) ^ 3000
                                                                     have q16 := fun (q11 : q12 ≤ 0) => have q15 := (fun (q13 : 0 < q4 ^ 100) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 3000 q13) q11 :);
                                                                       (HeckeWeil.Money.refuteLt _ _ q15 :)
                                                                     let q18 := q12⁻¹
                                                                     have q22 := fun (q17 : q18 ≤ 0) => have q21 := (fun (q19 : 0 < q12) => have q20 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q12) q19 :);
                                                                       (HeckeWeil.Money.absurdLt _ _ q20 q17 :) :); (HeckeWeil.Money.refuteLt _ _ q21 :)
                                                                     have q27 := fun (q23 : HeckeWeil.Money.NormLemma.qp 0 1 * q18 ≤ 0) => have q26 := (fun (q24 : 0 < q18) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos q18 _
                                                                       (@HeckeWeil.Money.DB.scaleSame 0 1 q18) q24) q23 :); (HeckeWeil.Money.refuteLt _ _ q26 :)
                                                                     have q28 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
                                                                     have q29 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                     have q30 := HeckeWeil.Money.NormLemma.tr _ _ _ q29 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                                                                     have q31 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q30
                                                                     have q32 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q31 (HeckeWeil.Money.NormLemma.qp_nat 2999)
                                                                     have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (HeckeWeil.Money.NormLemma.rpnat (q4 ^ 100) 2999)
                                                                     have q34 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _
                                                                       (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000) q33
                                                                     have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q34)
                                                                     have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ q35 (HeckeWeil.Money.NormLemma.ti1' q18)
                                                                     have q37 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                     have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ q37 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                                     have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q28 q36) q38
                                                                     have q40 := HeckeWeil.Money.NormLemma.ticomm q18 (HeckeWeil.Money.NormLemma.qp 0 1)
                                                                     have q41 := HeckeWeil.Money.NormLemma.tr _ (1 / Param.P p ^ 3000 * 2⁻¹) _ (HeckeWeil.Money.Translate.rdiv (δ p) 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q39 q40)
                                                                     have q42 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q41
                                                                     have q46 := fun (q1 : ¬0 < δ p / 2) => have q43 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q42 q1) :);
                                                                       have q44 := (HeckeWeil.Money.protectCut _ q22 (HeckeWeil.Money.protectCut _ q27 q43) :);
                                                                       (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 q10) (HeckeWeil.Money.protectCut _ q16 q44) :)
                                                                     exact Classical.byContradiction q46))

def grid := (hasGrid p).choose

variable {X : Type u} [Flags X]

/-- Round on a fine mesh after clipping, then center. -/
def mesh (x : X) : X :=
  shift ((grid p).round x) (-len ((grid p).round x))

lemma mesh_len (hn : rate X = 1) (x : X) : len (mesh p x) = 0 := by
  simp [mesh, len_shift, hn]

lemma mesh_simple (x : X) : Simple (mesh p x) :=
  ((grid p).supports_round x).simple.shift _

lemma mesh_cut (x : X) (P : Obj X → Prop) (ht : P ⊤) (hb : P ⊥)
    (hx : ∀ t, P (cut x t)) (t) : P (cut (mesh p x) t) := by
  rw [mesh, cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i => by rw [Levels.cut_round]; apply hx) _

lemma grid_spec :
    (grid p).lo = -(2*p.P) ∧ (grid p).hi = 2*p.P ∧ (grid p).mesh ≤ δ p / 2 :=
  (hasGrid p).choose_spec

lemma mesh_cap (hn : rate X = 1) (x : X) : InCap (-(p.P^2)) (p.P^2) (mesh p x) := by
  have h := ((grid p).supports_round x).cap
  rw [(grid_spec p).1, (grid_spec p).2.1] at h
  have l := len_mono h.1
  have r := len_mono h.2
  rw [len_anchor, hn] at l r
  have : 4*p.P ≤ p.P^2 := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                              have q3 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
                              have q4 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
                              have q5 := HeckeWeil.Money.payLeaf 69320000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q5
                              let q8 : ℝ := Nat.cast p.t
                              let q9 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                              have q14 := fun (q7 : q9 ≤ 0) (q10 : 0 < q8) => have q13 := (fun (q11 : 0 < log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q11 q10) q7 :);
                                (HeckeWeil.Money.refuteLt _ _ q13 :)
                              let q16 : ℝ := Nat.cast (Param.r p)
                              let q17 := q16 ^ 100
                              let q18 := log q17
                              let q19 := log q16
                              let q20 := HeckeWeil.Money.scale 100 q19
                              let q21 := log (q17 ^ 2)
                              let q22 := HeckeWeil.Money.scale 2 q18
                              let q23 := log (HeckeWeil.Money.NormLemma.qp 3 0 * q17)
                              let q24 := log (HeckeWeil.Money.NormLemma.qp 3 0) + q18
                              let q25 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                              let q26 := HeckeWeil.Money.scale 16 q9
                              let q32 := log q8
                              have q41 := HeckeWeil.Money.payLeaf 0 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q19
                              let q42 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 q18
                              let q43 := HeckeWeil.Money.scale 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q9
                              let q44 := q43 + HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log 1)
                              have q45 := HeckeWeil.Money.payRight _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q41)
                              have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q45
                              let q47 := HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q21
                              let q48 := HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q23
                              let q49 := HeckeWeil.Money.scale 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q25
                              let q50 := HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q49
                              let q51 := q47 + q48 + q50
                              let q52 := log q9
                              let q53 := HeckeWeil.Money.scale 1733 q52
                              let q54 := HeckeWeil.Money.scale 1733 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q53
                              let q55 := HeckeWeil.Money.scale 1733 q32 + HeckeWeil.Money.scale 1733 (log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              let q56 := q54 + q55
                              let q57 := q51 + q56
                              let q58 := HeckeWeil.Money.scale 0 q19
                              let q59 := q42 + q58
                              let q60 := q42 + HeckeWeil.Money.scale 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q19
                              let q61 := q44 + q60
                              let q62 := HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q61 + q57
                              have q63 := HeckeWeil.Money.payScale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 100
                                (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q44 + q59) + q57) q62 q19 (HeckeWeil.Money.payLeft _ _ _ q57 _ q46)
                              have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q59 _ q44 q18
                                (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q42 _ q58 q18
                                (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q18)))
                              have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 _ _ q44 q18
                                (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 _ _ q58 q18
                                (@HeckeWeil.Money.payLeaf 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 q18)))
                              let q67 := HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q18 + q58
                              let q68 := q44 + q67
                              let q69 := HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68
                              have q70 := HeckeWeil.Money.payScale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 2 (q69 + q57)
                                (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q44 + (HeckeWeil.Money.scale 37500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010398 q18 + q58)) + q57) q18
                                (HeckeWeil.Money.payLeft _ _ _ q57 _ q66)
                              have q71 := HeckeWeil.Money.payLeft _ _ _ q56 _ (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ _ q50 q21
                                (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q47 _ q48 q21
                                (@HeckeWeil.Money.payLeaf 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q21)))
                              have q73 := HeckeWeil.Money.payLeaf 0 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                              have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q73
                              let q75 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 q21
                              let q76 := q75 + q48
                              let q77 := q76 + q50
                              let q78 := q77 + q56
                              have q79 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q74)
                              let q80 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68
                              let q81 := q80 + q78
                              have q82 := HeckeWeil.Money.payScale 1733 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q81 (q69 + q78) 1 q79
                              have q83 := HeckeWeil.Money.payLeaf 1733 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                              have q84 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 (log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ q83
                              have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q84
                              have q86 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q85)
                              have q87 := HeckeWeil.Money.payScale 1733 1 q81 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3466
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68 + q78) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q86
                              have q90 := HeckeWeil.Money.payRight _ _ _ q77 _ (@HeckeWeil.Money.payRight 1733 q55 _ q54 _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
                              have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q44 q67 _
                                (@HeckeWeil.Money.payRight 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ _ q43 _
                                (@HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _)))
                              let q93 := q54 + (HeckeWeil.Money.scale 1733 q32 + HeckeWeil.Money.scale 3466 (log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                              have q95 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q50 q76 _
                                (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ _ q49 _
                                (@HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _)))
                              let q96 := q43 + HeckeWeil.Money.scale 0 (log 1) + q67
                              let q97 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q96
                              have q98 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
                              have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q99
                              let q101 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q49
                              let q102 := q76 + q101 + q93
                              have q103 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q100)
                              have q104 := HeckeWeil.Money.payScale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 2 (q97 + q102)
                                (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q96 + q102) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q103
                              have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q44 q67 _
                                (@HeckeWeil.Money.payRight 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ _ q43 _
                                (@HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _)))
                              have q106 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 (HeckeWeil.Money.payLeft _ _ _ q102 _ q105)
                              have q108 := HeckeWeil.Money.payLeft _ _ _ q101 _ (@HeckeWeil.Money.payRight 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q48 q75 q23
                                (@HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q23))
                              let q109 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68
                              have q110 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q108)
                              have q111 := HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                              let q112 := HeckeWeil.Money.scale 0 q23
                              let q113 := q75 + q112
                              have q114 := HeckeWeil.Money.payRight _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q111)
                              have q115 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q114)
                              have q116 := HeckeWeil.Money.payRight _ _ _ q44 _ (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q42 q58 q18
                                (@HeckeWeil.Money.payLeaf 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q18))
                              have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q116
                              let q118 := q113 + q50
                              let q119 := q118 + q93
                              have q120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 (HeckeWeil.Money.payLeft _ _ _ q119 _ q117)
                              have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 _ q44 q59 q9
                                (@HeckeWeil.Money.payLeft 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 _ q43 _ q9
                                (@HeckeWeil.Money.payLeaf 0 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q9)))
                              have q124 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q50 _ q113 q25
                                (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q49 _ _ q25
                                (@HeckeWeil.Money.payLeaf 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q25)))
                              let q125 := HeckeWeil.Money.scale 0 q9
                              let q126 := q125 + HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log 1)
                              let q127 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q126 + q59)
                              have q129 := HeckeWeil.Money.payLeaf 0 1733 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                              let q130 := HeckeWeil.Money.scale 0 q32 + HeckeWeil.Money.scale 3466 (log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              have q131 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q129)
                              let q132 := q113 + (HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log
                                (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000693200 q25)
                              have q133 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q131)
                              have q134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1733 q32)
                              have q135 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q134)
                              have q136 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q133 (HeckeWeil.Money.payRight _ _ _ q127 _ q135)
                              have q137 := HeckeWeil.Money.payRight 1733 q53 (HeckeWeil.Money.scale 3466 q52) (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) q52 (HeckeWeil.Money.payLeaf 1733 1733 q52)
                              have q138 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q137)
                              have q140 := HeckeWeil.Money.payLeaf 1733 1733 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q32) _ q140
                              let q142 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 3466 q52
                              have q143 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q142 _ q141)
                              have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1733 q32)
                              have q145 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q142 _ q144)
                              let q147 := q142 + q55
                              have q148 := HeckeWeil.Money.payLeft _ _ _ q147 _ (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q50 _ q113 q25
                                (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q49 _ _ q25
                                (@HeckeWeil.Money.payLeaf 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q25)))
                              have q151 := HeckeWeil.Money.payLeft _ _ _ q147 _ (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _ q113 q50 q21
                                (@HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q47 q75 q112 q21
                                (@HeckeWeil.Money.payLeaf 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q21)))
                              let q152 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q126 + q60)
                              have q153 := HeckeWeil.Money.payLeaf 0 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 q23
                              have q154 := HeckeWeil.Money.payLeft 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (q47 + q112) (q47 + q48) q50 q23
                                (HeckeWeil.Money.payRight _ _ _ q47 _ q153)
                              have q155 := HeckeWeil.Money.payRight _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q154)
                              have q157 := HeckeWeil.Money.payLeaf 0 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q9
                              have q158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 (log 1)) _ q157
                              have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q158)
                              have q160 := HeckeWeil.Money.payLeft _ _ _ (q51 + q147) _ q159
                              have q162 := HeckeWeil.Money.payLeaf 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 6932 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q162
                              have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q163
                              let q165 := q51 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q53 + q55)
                              have q166 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q164)
                              let q167 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q61
                              let q168 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q61
                              have q169 := HeckeWeil.Money.payScale 1733 4 (q167 + q165) (q168 + q165) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q166
                              have q170 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q169 (@HeckeWeil.Money.payRight 1733 q165 _ q168 q52 (@HeckeWeil.Money.payRight 1733 _ q147 q51 q52 (@HeckeWeil.Money.payLeft 1733 _ q142 q55 q52 q137)))
                              have q171 := HeckeWeil.Money.payRight _ _ _ q167 _ (@HeckeWeil.Money.payRight 1733 _ q56 q51 _ (@HeckeWeil.Money.payLeft 1733 _ q54 q55 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q129)))
                              have q172 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q174 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q174
                              have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q175
                              have q177 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q176)
                              let q178 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932
                                (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q61 + q57
                              have q179 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q178 (q167 + q57) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q177
                              have q180 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q178 q62 1
                                (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q57 _
                                (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q61 _ q74))
                              have q185 := fun (q15 : q18 = q20 → q21 = q22 → log 1 = 0 → log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → q23 = q24 → q25 = q9 → q25 ≤ q19 → q21 < q23 → 0 < q9 → q26 ≤ log (HeckeWeil.Money.NormLemma.qp 1 0)) (q27 : q21 < q23) (q28 : q25 ≤ q19) (q29 : q25 = q9)
                                (q30 : q23 = q24) (q31 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q32) (q33 : log
                                (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q34 : HeckeWeil.Money.scale 10000 (log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q35 : log 1 = 0) (q36 : log (rexp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                (q37 : HeckeWeil.Money.scale 1
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                (q38 : q21 = q22) (q39 : q18 = q20) => have q65 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q63 (HeckeWeil.Money.payLeft _ _ _ q57 _ q64) (HeckeWeil.Money.flipEq _ _ q39) :);
                                have q72 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q70 (HeckeWeil.Money.payRight _ _ _ q69 _ q71) (HeckeWeil.Money.flipEq _ _ q38) :); have q88 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q82 q87
                                (@HeckeWeil.Money.flipEq _ _ q37) :); have q89 := (HeckeWeil.Money.stepLL _ _ _ q65 (HeckeWeil.Money.stepLL _ _ _ q72 q88) :); have q91 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q86
                                (HeckeWeil.Money.payRight _ _ _ q80 _ q90) (@HeckeWeil.Money.flipEq _ _ q36) :); have q94 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q77 + q93) _ q92)
                                (@HeckeWeil.Money.payZero 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003466 _) (HeckeWeil.Money.weakenEq _ _ q35) :);
                                have q107 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q97 _ q95) q106 (@HeckeWeil.Money.weakenEq _ _ q33) :); have q121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q110 q120
                                (HeckeWeil.Money.weakenEq _ _ q30) :); have q122 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q91 q94) (HeckeWeil.Money.stepLL _ _ _ q107 q121) :);
                                have q128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q123) (HeckeWeil.Money.payRight _ _ _ q127 _ q124) (HeckeWeil.Money.flipEq _ _ q29) :);
                                have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q127 _ q143) (HeckeWeil.Money.payRight _ _ _ q127 _ q145) q31 :); have q149 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payRight _ _ _ q127 _ q148) (@HeckeWeil.Money.payLeft 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q127 _ _ q19
                                (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 _ _ _ q19
                                (@HeckeWeil.Money.payRight 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 q59 q60 q126 q19 (HeckeWeil.Money.payRight _ _ _ q42 _ q41)))) q28 :);
                                have q156 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q152 _ q151) q155 q27 :); have q184 := (fun (q40 : 0 < q9) => have q139 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q136
                                (HeckeWeil.Money.payRight _ _ _ q127 _ q138) (@HeckeWeil.Money.flipEq q52 _ (@HeckeWeil.Money.DB.mulLogP _ q8 q40)) :); have q150 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q128 q139)
                                (HeckeWeil.Money.stepLL _ _ _ q146 q149) :); have q161 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                (@HeckeWeil.Money.payZero 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346600 _) q160 q40 :); have q173 := (HeckeWeil.Money.Bridge.cmpLe _ q26 _
                                (@HeckeWeil.Money.Bridge.dyadic _ q9 q52 (@HeckeWeil.Money.Bridge.right q9) 4) _ _ _ q172 q40 (q15 q39 q38 q35 q33 q30 q29 q28 q27 q40) :); have q181 := (HeckeWeil.Money.stepLT _ _ _
                                (HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q171 q173) (HeckeWeil.Money.payLt _ _ _ _ _ _ q179 q180 q34) :); have q182 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q156 q161) q181 :);
                                have q183 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q89 q122) (HeckeWeil.Money.stepLT _ _ _ q150 q182) :); (HeckeWeil.Money.crash _ q183 :) :); (HeckeWeil.Money.refuteLt _ _ q184 :)
                              let q196 := HeckeWeil.Money.scale 1 q21
                              have q197 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeaf 0 100 q19)
                              let q198 := HeckeWeil.Money.scale 1 q23
                              let q199 := HeckeWeil.Money.scale 100 q25
                              let q200 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q199
                              let q201 := q198 + q200
                              let q202 := HeckeWeil.Money.scale 100 q9
                              let q203 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q202
                              let q204 := HeckeWeil.Money.scale 1 (log 1) + q22
                              let q205 := q203 + q204
                              have q206 := HeckeWeil.Money.payRight _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q197)
                              let q207 := q58 + q196 + q201
                              let q208 := q20 + q196 + q201
                              let q209 := q205 + q208
                              have q210 := HeckeWeil.Money.payScale 1 100 (q205 + q207) q209 q19 q206
                              have q211 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payRight 1 q204 _ q203 q18 (@HeckeWeil.Money.payRight 1 q22 _ _ q18 (@HeckeWeil.Money.payLeaf 2 1 q18)))
                              have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 1 2 q18)
                              have q214 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payRight _ _ _ q203 _ q213)
                              let q215 := HeckeWeil.Money.scale 1 q18
                              let q216 := HeckeWeil.Money.scale 1 (log 1) + q215
                              let q217 := q203 + q216
                              have q218 := HeckeWeil.Money.payScale 1 2 (q217 + q207) (q203 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 3 q18) + q207) q18 q214
                              have q219 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payLeft 1 _ _ q201 q21 (@HeckeWeil.Money.payRight 1 q196 _ q58 q21 (@HeckeWeil.Money.payLeaf 1 1 q21)))
                              let q221 := q58 + HeckeWeil.Money.scale 2 q21
                              have q222 := HeckeWeil.Money.payLeft _ _ _ (q221 + q201) _ (@HeckeWeil.Money.payRight 1 _ q216 q203 _ (@HeckeWeil.Money.payLeft 1 _ _ q215 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                              have q224 := HeckeWeil.Money.payRight _ _ _ q221 _ (@HeckeWeil.Money.payRight 1 _ q200 q198 _ (@HeckeWeil.Money.payLeft 1 _ _ q199 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                              let q225 := HeckeWeil.Money.scale 0 (log 1) + q215
                              let q226 := q203 + q225
                              let q227 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q199
                              let q228 := q221 + (q198 + q227)
                              have q229 := HeckeWeil.Money.payLeft _ _ _ q228 _ (@HeckeWeil.Money.payLeft 2 q203 _ q225 _ (@HeckeWeil.Money.payLeft 2 _ _ q202 _ (@HeckeWeil.Money.payLeaf 2 2 _)))
                              let q230 := HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q202
                              have q231 := HeckeWeil.Money.payScale 1 2 (q226 + q228) (q230 + q225 + q228) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q229
                              have q232 := HeckeWeil.Money.payLeft _ _ _ q215 _ (HeckeWeil.Money.payLeaf 0 1 (log 1))
                              have q233 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q232)
                              have q235 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payLeaf 0 1 q23)
                              have q236 := HeckeWeil.Money.payRight 1 (q112 + q227) (q198 + q227) q221 q23 q235
                              let q237 := q230 + q216
                              have q238 := HeckeWeil.Money.payLeaf 0 1 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                              have q239 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q199 _ q238)
                              have q240 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q221 _ q239)
                              have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q18)
                              let q242 := q112 + q200
                              let q243 := q221 + q242
                              have q244 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q241)
                              have q248 := HeckeWeil.Money.payLeft _ _ _ q243 _ (@HeckeWeil.Money.payLeft 100 _ q230 q204 q9 (@HeckeWeil.Money.payRight 100 q125 q202 _ q9 (@HeckeWeil.Money.payLeaf 0 100 q9)))
                              have q249 := HeckeWeil.Money.payRight _ _ _ q221 _ (@HeckeWeil.Money.payRight 100 q200 _ q112 q25 (@HeckeWeil.Money.payRight 100 q199 _ _ q25 (@HeckeWeil.Money.payLeaf 100 100 q25)))
                              let q250 := HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125 + q204
                              have q253 := HeckeWeil.Money.payLeft _ _ _ q242 _ (@HeckeWeil.Money.payRight 1 q196 _ q20 q21 (@HeckeWeil.Money.payLeaf 1 1 q21))
                              have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 68 q9)
                              have q256 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q255)
                              have q258 := HeckeWeil.Money.payLeaf 2 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              let q259 := HeckeWeil.Money.scale 68 q9
                              have q260 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q258)
                              have q261 := HeckeWeil.Money.payLeft _ _ _ q208 _ (@HeckeWeil.Money.payLeft 32 _ q203 q204 q9 (@HeckeWeil.Money.payRight 32 q259 q202 _ q9 (@HeckeWeil.Money.payLeaf 68 32 q9)))
                              have q262 := HeckeWeil.Money.payScale 2 16 (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q259 + q204 + q208) q209 q9 q261
                              have q268 := fun (q186 : q18 = q20) (q187 : q21 = q22) (q188 : log 1 = 0) (q189 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
                                (q190 : q23 = q24) (q191 : q25 = q9) (q192 : q25 ≤ q19) (q193 : q21 < q23) (q194 : 0 < q9) => have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210 q211 (HeckeWeil.Money.flipEq _ _ q186) :);
                                have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q219 (HeckeWeil.Money.flipEq _ _ q187) :); have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 (@HeckeWeil.Money.payZero 1 _)
                                (HeckeWeil.Money.weakenEq _ _ q188) :); have q234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q226 _ q224) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q231 q233)
                                (@HeckeWeil.Money.weakenEq _ _ q189) :); have q245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q237 _ q236) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q240 q244)
                                (HeckeWeil.Money.weakenEq _ _ q190) :); have q246 := (HeckeWeil.Money.stepLL _ _ _ q223 (HeckeWeil.Money.stepLL _ _ _ q234 q245) :); have q247 := (HeckeWeil.Money.stepLL _ _ _
                                (HeckeWeil.Money.stepLL _ _ _ q212 q220) q246 :); have q251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q248 (HeckeWeil.Money.payRight _ _ _ q250 _ q249) (HeckeWeil.Money.flipEq _ _ q191) :);
                                have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q249) (@HeckeWeil.Money.payRight 100 q243 _ q250 q19 (@HeckeWeil.Money.payLeft 100 q221 _ q242 q19
                                (@HeckeWeil.Money.payLeft 100 q58 q20 _ q19 (HeckeWeil.Money.payLeaf 0 100 q19)))) q192 :); have q254 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q253)
                                (@HeckeWeil.Money.payRight 1 _ q208 q250 q23 (@HeckeWeil.Money.payRight 1 q242 q201 _ q23 (@HeckeWeil.Money.payLeft 1 q112 q198 q200 q23 (HeckeWeil.Money.payLeaf 0 1 q23)))) q193 :);
                                have q257 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 68 _) q256 q194 :); have q267 := (fun (q195 : log (HeckeWeil.Money.NormLemma.qp 1 0) < q26) =>
                                have q263 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q260) q262 q195 :); have q264 := (HeckeWeil.Money.stepTT _ _ _ q254 (HeckeWeil.Money.stepTT _ _ _ q257 q263) :);
                                have q265 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q251 q252) q264 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q247 q265) :) :); (HeckeWeil.Money.refuteLt _ _ q267 :)
                              have q273 := fun (q269 : 0 < HeckeWeil.Money.NormLemma.qp 3 0 * q17) => have q272 := (fun (q270 : q17 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.np q17 _
                                (@HeckeWeil.Money.DB.scaleSame 3 0 q17) q270) q269 :); (HeckeWeil.Money.refuteLe _ _ q272 :)
                              have q274 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.NormLemma.qp_nat 99)
                              have q275 := HeckeWeil.Money.NormLemma.tr _ _ _ q274 (HeckeWeil.Money.NormLemma.rpnat q16 99)
                              have q276 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q16 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q275
                              have q277 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q276
                              have q278 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2)
                                (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q17 _ _ q276 (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q17 1))
                              have q279 := HeckeWeil.Money.Translate.r_le (4 * Param.P p) _ _ _ q277 q278
                              have q283 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q284 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q8)
                              have q285 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q284
                              have q286 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q285
                              have q287 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) q286
                              have q288 := HeckeWeil.Money.Translate.yes _ _ q287 (Param.r_eq p)
                              have q289 := HeckeWeil.Money.DB.logPosLe _ _ q283 (HeckeWeil.Money.flipEq _ _ q288)
                              have q290 := HeckeWeil.Money.NormLemma.ticomm q8 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q291 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q292 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q293 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q294 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q293
                              have q295 := HeckeWeil.Money.NormLemma.tr _ _ _ q294 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q296 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q295
                              have q297 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q296) (HeckeWeil.Money.NormLemma.rr q8)
                              have q298 := HeckeWeil.Money.Translate.yes _ _ q297 (Param.t_big p)
                              have q299 := HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) q298
                              have q300 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                              have q305 := fun (q1 : ¬4 * Param.P p ≤ Param.P p ^ 2) => have q280 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q279 q1) :); have q281 := (HeckeWeil.Money.stepLT _ _ _
                                (HeckeWeil.Money.DB.evenNN q17 1) q280 :); have q282 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ q273 q281) :); have q301 := (HeckeWeil.Money.protectCut _ q185
                                (HeckeWeil.Money.protectCut _ q268) (HeckeWeil.Money.DB.logPosLt _ _ q282 q280) q289 (HeckeWeil.Money.DB.rpLog _ _ _ q290 q291) (HeckeWeil.Money.DB.mulLogP _ _ q281) q299
                                (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) HeckeWeil.Money.LogConst.upper log_one (@log_exp _) q300 (HeckeWeil.Money.DB.powLog q17 2) (HeckeWeil.Money.DB.powLog q16 100) :);
                                have q302 := (HeckeWeil.Money.protectCut _ q14 q301 (@HeckeWeil.Money.stepTL _ _ q8 (@exp_pos _) q298) :); have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q6 (@HeckeWeil.Money.payZero 10000 _) q302 :);
                                have q304 := (HeckeWeil.Money.stepTT _ _ _ q3 (HeckeWeil.Money.stepTL _ _ _ q4 q303) :); (HeckeWeil.Money.crash _ q304 :)
                              exact Classical.byContradiction q305)
  refine (h.shift _).mono ?_ ?_ <;> linarith

private lemma clip_point {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (max (min t a) (-a) - t)^2 ≤ 2 * exp (-a) * (exp t + exp (-t)) := by
  have h (s) (hs : a ≤ s) : (s-a)^2 ≤ 2 * exp (-a) * exp s := by
    have k := pow_div_factorial_le_exp _ (sub_nonneg.mpr hs) 2
    norm_num [Nat.factorial] at k
    rw [mul_assoc, ←exp_add, neg_add_eq_sub]
    linarith
  rw [mul_add]
  rcases le_total a t with ht|ht
  · rw [min_eq_right ht, max_eq_left (by linarith), show (a-t)^2 = (t-a)^2 by ring]
    exact (h t ht).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left ht]
  rcases le_total (-a) t with h'|h'
  · rw [max_eq_left h', sub_self]
    rw [zero_pow (by decide)]
    positivity
  · rw [max_eq_right h', show -a-t = -t-a by ring]
    exact (h (-t) (by linarith)).trans (le_add_of_nonneg_left (by positivity))

variable [FlagTheory.{u}] {p} {x : X}

structure Regular (p : Param) (x : X) : Prop where
  norm : rate X = 1
  center : len x = 0
  upper : Bnd 0 x 1 p.P
  lower : Bnd x 0 1 p.P

lemma Regular.clip_dist (h : Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P)) ≤ δ p / 2 := by
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q4 : ℝ := Nat.cast (Param.r p) ^ 100
                              let q5 := (q4 ^ 3000)⁻¹
                              have q9 := fun (q3 : HeckeWeil.Money.NormLemma.qp 0 1 * q5 < 0) => have q8 := (fun (q6 : 0 ≤ q5) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q5 _
                                (@HeckeWeil.Money.DB.scaleSame 0 1 q5) q6) q3 :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                              have q10 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
                              have q11 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r p))
                              have q12 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q11 (HeckeWeil.Money.NormLemma.qp_nat 99)
                              have q13 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r p)) 99
                              have q14 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r p)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100)
                                (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13)
                              have q15 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q14 (HeckeWeil.Money.NormLemma.qp_nat 2999)
                              have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ q15 (HeckeWeil.Money.NormLemma.rpnat q4 2999)
                              have q17 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000) q16
                              have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q17)
                              have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ q18 (HeckeWeil.Money.NormLemma.ti1' q5)
                              have q20 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                              have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                              have q22 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q19) q21
                              have q23 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 0 1)
                              have q24 := HeckeWeil.Money.NormLemma.tr _ (1 / Param.P p ^ 3000 * 2⁻¹) _ (HeckeWeil.Money.Translate.rdiv (δ p) 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q22 q23)
                              have q25 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q24
                              have q27 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q4 ^ 3000)) (HeckeWeil.Money.DB.evenNN q4 1500)
                              have q29 := fun (q1 : ¬0 ≤ δ p / 2) => have q26 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q25 q1) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q9 q26) q27 :)
                              exact Classical.byContradiction q29))
  rw [dist_sq_clip]
  have plus : Bill (displ 0 x) (fun t => exp t) (exp p.P) := by
    simpa [Moment] using h.upper.moment
  have minus : Bill (displ 0 x) (fun t => exp (-t)) (exp p.P) := by
    simpa [Moment] using h.lower.reverse
  refine (((plus.add minus).scale (by positivity)).mono (by fun_prop)
    (fun _ => sq_nonneg _) (clip_point (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r p))
                                            have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q3 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                            have q5 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r p)) 99
                                            have q6 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r p)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100)
                                              (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                                            have q7 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q6
                                            have q8 := HeckeWeil.Money.Translate.r_le _ (2 * Param.P p) _ _ (HeckeWeil.Money.NormLemma.rr 0) q7
                                            have q11 := fun (q1 : ¬0 ≤ 2 * Param.P p) => have q9 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q8 q1) :); (HeckeWeil.Money.badPair _ _ q9 (@HeckeWeil.Money.DB.Same.nn _ _
                                              (@HeckeWeil.Money.DB.scaleSame 1 0 _) (@HeckeWeil.Money.DB.evenNN _ 50)) :)
                                            exact Classical.byContradiction q11)))).bound.trans ?_
  rw [← two_mul, mul_mul_mul_comm, ← exp_add, show -(2*p.P)+p.P = -p.P by ring]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * 2 * rexp (-Param.P p)
   let q4 : ℝ := Nat.cast (Param.r p)
   let q5 := log q4
   let q6 := q4 ^ 100
   let q7 := q6 ^ 3000
   let q8 := log q7
   let q9 := HeckeWeil.Money.scale 40 q8
   let q10 := q7⁻¹
   let q11 := log q10
   let q12 := HeckeWeil.Money.scale 40 q11
   let q13 := q9 + q12
   have q14 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payLeaf 0 137438941472000 q5)
   let q15 : ℝ := Nat.cast p.t
   let q16 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q15
   let q17 := HeckeWeil.Money.scale 137438941472000 q16
   let q18 := log q6
   let q19 := HeckeWeil.Money.scale 1374389534720 q18
   let q20 := q17 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232040 (log 1) + q19)
   let q21 := HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 1 + HeckeWeil.Money.scale 20 q6
   let q22 := -q6
   let q23 := HeckeWeil.Money.scale 20 q22
   let q24 := q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q25 := q21 + q24
   have q26 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q14)
   let q27 := HeckeWeil.Money.NormLemma.qp 0 1 * q10
   let q28 := log q27
   let q29 := HeckeWeil.Money.scale 40 q28 + HeckeWeil.Money.scale 40 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q30 := log (q27 ^ 2)
   let q31 := HeckeWeil.Money.scale 20 q30
   let q32 := log (rexp q22)
   let q33 := HeckeWeil.Money.scale 20 q32
   let q34 := log (HeckeWeil.Money.NormLemma.qp 3 0 * rexp q22)
   let q35 := HeckeWeil.Money.scale 20 q34
   let q36 := q33 + q35
   let q37 := q31 + q36
   let q38 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q15)
   let q39 := HeckeWeil.Money.scale 137438941472000 q38
   let q40 := q39 + HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q41 := HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q40
   let q42 := log q16
   let q43 := HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 q42
   let q44 := HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 (log q15)
   let q45 := q44 + HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q46 := q43 + q45
   let q47 := q41 + q46
   let q48 := q29 + q37 + q47
   let q49 := HeckeWeil.Money.scale 0 q5
   let q50 := q49 + q13
   let q51 := HeckeWeil.Money.scale 137438941472000 q5 + q13
   let q52 := q20 + q51
   let q53 := q25 + q52
   have q54 := HeckeWeil.Money.payScale 1374389414720 100 (q25 + (q20 + q50) + q48) (q53 + q48) q5 (HeckeWeil.Money.payLeft _ _ _ q48 _ q26)
   have q55 := HeckeWeil.Money.payLeaf 1374389534720 1374389414720 q18
   have q56 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232040 (log 1)) _ q55
   have q57 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q56)
   have q58 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q57)
   have q59 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
   let q60 := q17 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232040 (log 1) + HeckeWeil.Money.scale 2748778949440 q18)
   have q61 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payRight 40 _ q13 q49 q8 (@HeckeWeil.Money.payLeft 40 _ q9 q12 q8 (@HeckeWeil.Money.payLeaf 0 40 q8)))
   have q62 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q61)
   have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232040 (log 1)) _ (HeckeWeil.Money.payLeaf 2748778949440 120000 q18)
   let q64 := HeckeWeil.Money.scale 0 q8
   let q65 := q49 + (q64 + q12)
   have q66 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q63)
   have q67 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q66)
   let q68 := HeckeWeil.Money.scale 2748779069440 q18
   let q69 := q17 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232040 (log 1) + q68)
   have q70 := HeckeWeil.Money.payScale 40 3000 (q25 + (q60 + q65) + q48) (q25 + (q69 + q65) + q48) q18 q67
   have q71 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q6 3000)
   have q72 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q54 q58 q59) (HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q70 q71)
   have q73 := HeckeWeil.Money.payRight _ _ _ q69 _ (@HeckeWeil.Money.payRight 40 _ q13 q49 q8 (@HeckeWeil.Money.payLeft 40 q64 q9 q12 q8 (@HeckeWeil.Money.payLeaf 0 40 q8)))
   have q74 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q73)
   have q75 := HeckeWeil.Money.payRight _ _ _ q69 _ (@HeckeWeil.Money.payRight 40 q13 _ q49 q11 (@HeckeWeil.Money.payRight 40 q12 _ q9 q11 (@HeckeWeil.Money.payLeaf 40 40 q11)))
   have q76 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q75)
   have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q74) q76 (@HeckeWeil.Money.flipEq q11 _ (@log_inv q7))
   have q78 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payLeft 40 _ q29 q37 q28 (@HeckeWeil.Money.payLeft 40 _ _ _ q28 (@HeckeWeil.Money.payLeaf 0 40 q28)))
   let q79 := q49 + (q9 + HeckeWeil.Money.scale 80 q11)
   let q80 := q69 + q79
   let q81 := q25 + q80
   let q82 := HeckeWeil.Money.scale 0 q28
   let q83 := q82 + HeckeWeil.Money.scale 40 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   have q84 := HeckeWeil.Money.payScale 20 2 (q81 + (q83 + q37 + q47)) (q81 + q48) q28 (HeckeWeil.Money.payRight _ _ _ q81 _ q78)
   have q85 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 20 q37 _ q83 q30 (@HeckeWeil.Money.payLeft 20 q31 _ q36 q30 (@HeckeWeil.Money.payLeaf 20 20 q30)))
   have q86 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 (HeckeWeil.Money.payRight _ _ _ q81 _ q85) (@HeckeWeil.Money.flipEq q30 _ (@HeckeWeil.Money.DB.powLog q27 2))
   have q87 := HeckeWeil.Money.payLeft _ _ _ q80 _ (@HeckeWeil.Money.payRight 20 _ q24 q21 q22 (@HeckeWeil.Money.payLeft 20 _ q23 _ q22 (@HeckeWeil.Money.payLeaf 0 20 q22)))
   let q88 := HeckeWeil.Money.scale 40 q30
   let q89 := q83 + (q88 + q36) + q47
   have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 1) _
     (HeckeWeil.Money.payLeaf 0 20 q6)
   let q91 := HeckeWeil.Money.scale 0 q22 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q92 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q90)
   have q93 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q92)
   have q94 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q22)
   have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q87) q93 q94
   have q96 := HeckeWeil.Money.stepLL _ _ _ q77 (HeckeWeil.Money.stepLL _ _ _ q86 q95)
   have q97 := HeckeWeil.Money.payRight _ _ _ q83 _ (@HeckeWeil.Money.payRight 20 _ q36 q88 q32 (@HeckeWeil.Money.payLeft 20 _ q33 q35 q32 (@HeckeWeil.Money.payLeaf 0 20 q32)))
   let q98 := HeckeWeil.Money.scale 0 q6
   let q99 := HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 1 + q98
   have q100 := HeckeWeil.Money.payRight _ _ _ (q99 + q91 + q80) _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q97)
   have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 20 q22)
   have q102 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q101)
   let q103 := HeckeWeil.Money.scale 0 q32
   let q104 := q88 + (q103 + q35)
   let q105 := q83 + q104
   let q106 := q105 + q47
   have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ q100 (HeckeWeil.Money.payLeft _ _ _ q106 _ q102) (HeckeWeil.Money.weakenEq _ _ (log_exp q22))
   have q108 := HeckeWeil.Money.payLeft _ _ _ q80 _
     (@HeckeWeil.Money.payLeft 467680483112004903312563530864257674477713039032320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q99 q24 _
     (@HeckeWeil.Money.payLeft 467680483112004903312563530864257674477713039032320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q98 _
     (@HeckeWeil.Money.payLeaf 3241493428449305984859377832420169941805029073533009919999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 467680483112004903312563530864257674477713039032320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q109 := HeckeWeil.Money.scale 3241493428449305984859377832420169941805029073533009919999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 1 + q98
   let q110 := q109 + q24
   let q111 := q110 + q80
   let q112 := q111 + q106
   have q113 := HeckeWeil.Money.payScale 46768048311200490331256353086425767447771303903232000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q112 (q99 + q24 + q80 + q106) 1
     (HeckeWeil.Money.payLeft _ _ _ q106 _ q108)
   have q114 := HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232000 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q114
   have q116 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q115)
   have q117 := HeckeWeil.Money.payLeft _ _ _ q106 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q116)
   have q118 := HeckeWeil.Money.payScale 46768048311200490331256353086425767447771303903232000 1 q112 (q109 + (q23 + (HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q80 + q106) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q117
   have q119 := HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q118 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q120 := HeckeWeil.Money.payRight _ _ _ q41 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 q45 _ q43 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 _ _ q44 _
     (@HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232000 46768048311200490331256353086425767447771303903232000 _)))
   have q121 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q120)
   have q122 := HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q121 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q123 := HeckeWeil.Money.stepLL _ _ _ q107 (HeckeWeil.Money.stepLL _ _ _ q119 q122)
   have q124 := HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232040 46768048311200490331256353086425767447771303903232020 (log 1)
   have q125 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q124)
   have q126 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q125)
   let q127 := q43 + (q44 + HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q128 := q41 + q127
   let q129 := q105 + q128
   have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 46768048311200490331256353086425767447771303903232020 _) (HeckeWeil.Money.payLeft _ _ _ q129 _ q126) (HeckeWeil.Money.flipEq _ _ log_one)
   have q131 := HeckeWeil.Money.payLeaf 93536096622400980662512706172851534895542607806464020 40 (log 1)
   have q132 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q131)
   let q133 := q109 + (q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490040
     (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q134 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q132)
   have q135 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000 40 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q135
   have q137 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q136)
   have q138 := HeckeWeil.Money.payLeft _ _ _ (q17 + (HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464060 (log 1) + q68) + q79) _ q137
   have q139 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q138)
   have q140 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q134) q139
   have q141 := HeckeWeil.Money.payLeft _ _ _ q128 _ (@HeckeWeil.Money.payLeft 40 q83 _ q104 _ (@HeckeWeil.Money.payRight 40 _ _ q82 _ (@HeckeWeil.Money.payLeaf 40 40 _)))
   let q142 := q17 + (HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464020 (log 1) + q68) + q79
   let q143 := q133 + q142
   have q144 := HeckeWeil.Money.payLe _ _ _ _ _ _ q140 (HeckeWeil.Money.payRight _ _ _ q143 _ q141) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
   let q145 := q82 + HeckeWeil.Money.scale 80 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q146 := q145 + q104
   have q147 := HeckeWeil.Money.payRight _ _ _ q146 _ (@HeckeWeil.Money.payLeft 20 _ q41 q127 _ (@HeckeWeil.Money.payLeft 20 _ _ q40 _ (@HeckeWeil.Money.payLeaf 0 20 _)))
   have q148 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490040 40 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q148
   have q150 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q149)
   let q151 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q40 + q127
   let q152 := q146 + q151
   have q153 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q150)
   let q154 := q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490080
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q155 := q109 + q154
   have q156 := HeckeWeil.Money.payScale 20 2 (q143 + q152) (q155 + q142 + q152) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q153
   have q157 := HeckeWeil.Money.payLeaf 93536096622400980662512706172851534895542607806464020 20 (log 1)
   have q158 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q157)
   have q159 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q158)
   have q160 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q156 (HeckeWeil.Money.payLeft _ _ _ q152 _ q159)
   have q161 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q143 _ q147) q160 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q162 := HeckeWeil.Money.stepLL _ _ _ q130 (HeckeWeil.Money.stepLL _ _ _ q144 q161)
   have q163 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q72 q96) (HeckeWeil.Money.stepLL _ _ _ q123 q162)
   have q164 := HeckeWeil.Money.payRight _ _ _ q145 _ (@HeckeWeil.Money.payRight 20 _ _ q88 q34 (@HeckeWeil.Money.payRight 20 _ q35 q103 q34 (@HeckeWeil.Money.payLeaf 0 20 q34)))
   let q165 := HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464040 (log 1) + q68
   let q166 := q155 + (q17 + q165 + q79)
   have q167 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q164)
   let q168 := HeckeWeil.Money.scale 0 q34
   have q169 := HeckeWeil.Money.payRight _ _ _ (q145 + (q88 + (q103 + q168))) _ (@HeckeWeil.Money.payLeft 20 _ q41 q127 _ (@HeckeWeil.Money.payLeft 20 _ _ q40 _ (@HeckeWeil.Money.payLeaf 0 20 _)))
   have q170 := HeckeWeil.Money.payRight _ _ _ q145 _ (@HeckeWeil.Money.payRight 20 _ _ q88 q32 (@HeckeWeil.Money.payLeft 20 q103 q33 q168 q32 (@HeckeWeil.Money.payLeaf 0 20 q32)))
   have q171 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q170)
   have q172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q166 _ q169) q171
   have q173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q174 := HeckeWeil.Money.NormLemma.tr _ _ _ q173 (HeckeWeil.Money.NormLemma.qp_mul 1 0 1 0 3 0 rfl)
   have q175 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q176 := HeckeWeil.Money.NormLemma.tr _ _ _ q175 (HeckeWeil.Money.NormLemma.rpnat q4 99)
   have q177 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q176
   have q178 := HeckeWeil.Money.NormLemma.co rexp _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q177)
   have q179 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q174 q178
   have q180 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
   have q181 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000) (@HeckeWeil.Money.NormLemma.tr _ _ q7
     (@HeckeWeil.Money.NormLemma.co₂ _ _ q6 _ _ q177 (@HeckeWeil.Money.NormLemma.qp_nat 2999)) (@HeckeWeil.Money.NormLemma.rpnat q6 2999))
   have q182 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q181)
   have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ q182 (HeckeWeil.Money.NormLemma.ti1' q10)
   have q184 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ q184 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
   have q186 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q180 q183) q185
   have q187 := HeckeWeil.Money.NormLemma.ticomm q10 (HeckeWeil.Money.NormLemma.qp 0 1)
   have q188 := HeckeWeil.Money.NormLemma.tr _ (1 / Param.P p ^ 3000 * 2⁻¹) _ (HeckeWeil.Money.Translate.rdiv (δ p) 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q186 q187)
   have q189 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q188 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q190 := HeckeWeil.Money.NormLemma.tr _ _ _ q189 (HeckeWeil.Money.NormLemma.rpnat q27 1)
   have q191 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (δ p / 2) 2) q190
   have q192 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q179 q191
   have q196 := HeckeWeil.Money.payRight _ _ _ q155 _ (@HeckeWeil.Money.payLeft 137438941472000 _ _ q79 q16 (@HeckeWeil.Money.payLeft 137438941472000 _ q17 q165 q16 (@HeckeWeil.Money.payLeaf 0 137438941472000 q16)))
   let q197 := q88 + (q33 + q168)
   let q198 := q145 + q197
   have q199 := HeckeWeil.Money.payLeft _ _ _ (q198 + q128) _ q196
   have q200 := HeckeWeil.Money.payLeaf 137438941472000 137438941472000 q38
   have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q200
   have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q201
   have q203 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q202)
   let q204 := HeckeWeil.Money.scale 0 q16
   let q205 := q204 + q165
   have q206 := HeckeWeil.Money.payRight _ _ _ (q155 + (q205 + q79)) _ q203
   have q207 := HeckeWeil.Money.NormLemma.ticomm q15 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q208 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q209 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q207 q208)
   have q210 := HeckeWeil.Money.payLeaf 40 40 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   have q211 := HeckeWeil.Money.payLeft _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q210)
   let q212 := HeckeWeil.Money.scale 274877882944000 q38
   let q213 := HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + (q212 + HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q214 := q213 + q127
   let q215 := q205 + q50
   let q216 := q155 + q215
   have q217 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payLeft _ _ _ q214 _ q211)
   have q218 := HeckeWeil.Money.payRight _ _ _ q205 _ (@HeckeWeil.Money.payRight 40 q13 _ q49 q11 (@HeckeWeil.Money.payRight 40 q12 _ q9 q11 (@HeckeWeil.Money.payLeaf 40 40 q11)))
   have q219 := HeckeWeil.Money.payLeft _ _ _ (q198 + q214) _ (HeckeWeil.Money.payRight _ _ _ q155 _ q218)
   have q220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 40 q28)
   have q221 := HeckeWeil.Money.payLeft _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q220)
   have q222 := HeckeWeil.Money.DB.rpPos _ q15 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q223 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q15)
   have q224 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q223
   have q225 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q224
   have q226 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q225
   have q227 := HeckeWeil.Money.Translate.yes _ _ q226 (Param.r_eq p)
   have q228 := HeckeWeil.Money.stepTL _ _ _ q222 (HeckeWeil.Money.flipEq _ _ q227)
   have q229 := HeckeWeil.Money.DB.evenPos _ 3000 (HeckeWeil.Money.DB.evenPos _ 100 q228)
   have q230 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q7) q229
   have q231 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 1 q10) q230
   have q232 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q231)
   have q233 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q217 q219) (HeckeWeil.Money.payRight _ _ _ q216 _ q221) q232
   have q234 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q199 q206 q209) q233
   have q236 := HeckeWeil.Money.payLeaf 0 46768048311200490331256353086425767447771303903232000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q212 _ q236)
   let q238 := HeckeWeil.Money.scale 0 (log q15) + HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q239 := HeckeWeil.Money.payLeft _ _ _ (q43 + q238) _ q237
   let q240 := q29 + q197
   have q241 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q239)
   have q242 := HeckeWeil.Money.payRight _ _ _ q213 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 q238 _ q43 _ (@HeckeWeil.Money.payLeft 46768048311200490331256353086425767447771303903232000 _ q44 _ _
     (@HeckeWeil.Money.payLeaf 0 46768048311200490331256353086425767447771303903232000 _)))
   have q243 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q242)
   let q244 := HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + (q212 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q245 := HeckeWeil.Money.payRight _ _ _ q244 _ (@HeckeWeil.Money.payLeft 46768048311200490331256353086425767447771303903232000 q43 _ q238 q42
     (@HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232000 46768048311200490331256353086425767447771303903232000 q42))
   have q246 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q245)
   have q255 := fun (q247 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q248 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q250 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q247 :); have q251 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q248 :);
     have q254 := (fun (q249 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q252 := (HeckeWeil.Money.stepTL _ _ _ q251 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q249) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q250 q252) :) :); (HeckeWeil.Money.refuteLe _ _ q254 :)
   have q256 := HeckeWeil.Money.protectCut _ q255 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q257 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q258 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q259 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q258
   have q260 := HeckeWeil.Money.NormLemma.tr _ _ _ q259 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q261 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q260
   have q262 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q261) (HeckeWeil.Money.NormLemma.rr q15)
   have q263 := HeckeWeil.Money.Translate.yes _ _ q262 (Param.t_big p)
   have q264 := HeckeWeil.Money.DB.mulPP _ _ q256 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q263)
   have q265 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q264)
   have q266 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q241 q243) q246 q265
   have q267 := HeckeWeil.Money.payLeft _ _ _ q215 _
     (@HeckeWeil.Money.payLeft 3241493428449305984859377832420169941805029073533009919999999999999999999999999999999999999999999971113107163031164785327168508604413546610074713610510107348 _ q109 q154 _
     (@HeckeWeil.Money.payLeft 3241493428449305984859377832420169941805029073533009919999999999999999999999999999999999999999999971113107163031164785327168508604413546610074713610510107348 _ _ q98 _
     (@HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447772678292766720 3241493428449305984859377832420169941805029073533009919999999999999999999999999999999999999999999971113107163031164785327168508604413546610074713610510107348 _)))
   let q268 := HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464000 q42
   let q269 := q240 + (q244 + (q268 + q238))
   let q270 := HeckeWeil.Money.scale 46768048311200490331256353086425767447772678292766720 1 + q98
   let q271 := q270 + q154 + q215 + q269
   have q272 := HeckeWeil.Money.payScale 467680483112004903312563530864257674477713039032319999999999999999999999999999999999999999999999995832218606699057103639758838350081308124379557583394908 6931 q271 (q216 + q269) 1
     (HeckeWeil.Money.payLeft _ _ _ q269 _ q267)
   have q273 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490080 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795575833949080000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q273
   have q275 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q274)
   have q276 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q275)
   let q277 := q270 + (q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9353609662240098066251270617285153489554260780646399999999999999999999999999999999999999999999999916650451980261598136538240092902861512255801470653341570080
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q215 + q269
   have q278 := HeckeWeil.Money.payScale 467680483112004903312563530864257674477713039032319999999999999999999999999999999999999999999999995832218606699057103639758838350081308124379557583394908 10000 q271 q277 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q276
   have q279 := HeckeWeil.Money.payLt _ _ _ _ _ _ q272 q278 HeckeWeil.Money.LogConst.lower
   have q280 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795575833949080080 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328265913271027100140651709402048431012005894819392490000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q280
   have q282 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q281)
   have q283 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q282)
   let q284 := q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795575833949080080
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q285 := q270 + q284 + q215 + q269
   have q286 := HeckeWeil.Money.payScale 467680483112004903312563530864257674477713039032319999999999999999999999999999999999999999999999995832826591327102710014065170940204843101200589481939249 10000 q285 q277 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q283
   have q287 := HeckeWeil.Money.payLeft _ _ _ q215 _
     (@HeckeWeil.Money.payLeft 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 q270 _ q284 _
     (@HeckeWeil.Money.payLeft 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 _ _ q98 _
     (@HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447772678292766720 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 _)))
   let q288 := HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113200699127787186307831021310586398144970258967095640788 1 + q98
   let q289 := q288 + q284
   let q290 := q289 + q215
   have q291 := HeckeWeil.Money.payScale 467680483112004903312563530864257674477713039032319999999999999999999999999999999999999999999999995832826591327102710014065170940204843101200589481939249 6932 q285 (q290 + q269) 1
     (HeckeWeil.Money.payLeft _ _ _ q269 _ q287)
   have q292 := HeckeWeil.Money.payLt _ _ _ _ _ _ q286 q291 HeckeWeil.Money.LogConst.upper
   have q293 := HeckeWeil.Money.stepLT _ _ _ q266 (HeckeWeil.Money.stepTT _ _ _ q279 q292)
   have q294 := HeckeWeil.Money.payRight _ _ _ q244 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 _ q238 q268 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232000 46768048311200490331256353086425767447771303903232000 _)))
   have q295 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q294)
   have q296 := HeckeWeil.Money.payRight _ _ _ q244 _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 _ q45 q268 _ (@HeckeWeil.Money.payLeft 46768048311200490331256353086425767447771303903232000 _ q44 _ _
     (@HeckeWeil.Money.payLeaf 0 46768048311200490331256353086425767447771303903232000 _)))
   have q297 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q296)
   have q298 := HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q297 (@HeckeWeil.Money.DB.logPosLe _ q15 (@exp_pos _) q263)
   have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q200
   have q300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q299
   let q301 := q268 + q45
   have q302 := HeckeWeil.Money.payRight _ _ _ q240 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q300)
   have q303 := HeckeWeil.Money.DB.logPosLe _ _ q222 (HeckeWeil.Money.flipEq _ _ q227)
   have q304 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q290 _ q302) (@HeckeWeil.Money.payLeft 137438941472000 q290 _ _ q5 (@HeckeWeil.Money.payRight 137438941472000 q215 _ q289 q5
     (@HeckeWeil.Money.payRight 137438941472000 q50 q51 q205 q5 q14))) q303
   have q305 := HeckeWeil.Money.payLeft _ _ _ q51 _ (@HeckeWeil.Money.payRight 1374389534720 _ q165 q204 q18 (@HeckeWeil.Money.payRight 1374389534720 q19 q68 _ q18 (@HeckeWeil.Money.payLeaf 1374389534720 1374389534720 q18)))
   let q306 := q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795625311972330000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q307 := HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113200699127787186307831021310586398144970257592706106068 1 + q98 + q306
   let q308 := HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + (q39 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q309 := q240 + (q308 + q301)
   have q310 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q305)
   let q311 := q205 + q51
   have q312 := HeckeWeil.Money.payLeft _ _ _ q311 _ (@HeckeWeil.Money.payLeft 1374389534720 _ q288 q306 _ (@HeckeWeil.Money.payLeft 1374389534720 _ _ q98 _
     (@HeckeWeil.Money.payLeaf 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113200699127787186307831021310586398144970257592706106068 1374389534720 _)))
   have q313 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q310 (HeckeWeil.Money.payLeft _ _ _ q309 _ q312)
   have q314 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795575833949080080 49478023249920 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q314
   have q316 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q315)
   have q317 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q311 _ q316)
   let q318 := q289 + q311 + q309
   have q319 := HeckeWeil.Money.payScale 1374389534720 36 q318 (q288 + q306 + q311 + q309) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q317
   have q320 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q313 (HeckeWeil.Money.payNeg _ _ _ _ q319)
   let q321 := HeckeWeil.Money.scale 93536096622400980662512706172851534895542607806464040 (log 1) + q19
   let q322 := q204 + q321
   let q323 := q322 + q51
   have q324 := HeckeWeil.Money.payScale 20 68719476736 (q307 + q323 + q309) q318 (q18 + 1 + -HeckeWeil.Money.scale 36 (log (HeckeWeil.Money.NormLemma.qp 1 0))) q320
   have q325 := HeckeWeil.Money.payLeft _ _ _ q309 _ (@HeckeWeil.Money.payLeft 20 q307 _ q323 q6 (@HeckeWeil.Money.payLeft 20 _ _ q306 q6 (@HeckeWeil.Money.payRight 20 q98 _ _ q6 (HeckeWeil.Money.payLeaf 0 20 q6))))
   have q326 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q6) 36 (HeckeWeil.Money.DB.evenPos _ 100 q228)
   have q327 := HeckeWeil.Money.stepLL _ _ _ q304 (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q325 q326)
   have q328 := HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232000 46768048311200490331256353086425767447771303903232000 q42
   have q329 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q328)
   let q330 := q23 + (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328172377174404699159989196695875579477110352211586026000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q331 := q21 + q330
   let q332 := q331 + q323
   have q333 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q329)
   have q334 := HeckeWeil.Money.payLeft _ _ _ q323 _ (@HeckeWeil.Money.payLeft 46768048311200490331256353086425767447771303903232000 q21 _ q330 _ (@HeckeWeil.Money.payLeft 46768048311200490331256353086425767447771303903232000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113153931079475985817499764957499972377522486288802874068 46768048311200490331256353086425767447771303903232000 _)))
   have q335 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q333 (HeckeWeil.Money.payLeft _ _ _ q309 _ q334)
   have q336 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958322186066990571036397588383500813081243795625311972330000 5986310183833662762400813195062498233314726899613696000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q336
   let q338 := HeckeWeil.Money.scale 3241961108932417989762690395951034199479506786572042239999999999999999999999999999999999999999999971113200699127787186307831021310586398144970257592706106068 1 + HeckeWeil.Money.scale 20 q6
   have q339 := HeckeWeil.Money.payRight _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q337)
   have q340 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q339)
   let q341 := q338 + q306 + q323 + q309
   have q342 := HeckeWeil.Money.payScale 46768048311200490331256353086425767447771303903232000 128 q341 (q338 + q330 + q323 + q309) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q340
   have q343 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q335 (HeckeWeil.Money.payNeg _ _ _ _ q342)
   let q344 := q240 + (q308 + q46)
   have q345 := HeckeWeil.Money.payScale 137438941472000 340282366920938463463374607431768211456 (q332 + q344) q341 (q42 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) q343
   have q346 := HeckeWeil.Money.payLeft _ _ _ q321 _ (HeckeWeil.Money.payLeaf 0 137438941472000 q16)
   have q347 := HeckeWeil.Money.payLeft 137438941472000 q322 (q17 + q321) q51 q16 q346
   have q348 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q347)
   have q349 := HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q348 (@HeckeWeil.Money.Bridge.tangent _ q16 q42 (@HeckeWeil.Money.Bridge.right q16) 128 q264)
   have q350 := HeckeWeil.Money.payLeaf 46768048311200490331256353086425767447771303903232040 46768048311200490331256353086425767447771303903232000 (log 1)
   have q351 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q350)
   have q352 := HeckeWeil.Money.payRight _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q351)
   have q353 := HeckeWeil.Money.payLeaf 4676804831120049033125635308642576744777130390323199999999999999999999999999999999999999999999999958328172377174404699159989196695875579477110352211586026000 93536096622400980662512706172851534895542607806464000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46768048311200490331256353086425767447771303903232000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q353
   have q355 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q354)
   have q356 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q355)
   have q357 := HeckeWeil.Money.payScale 46768048311200490331256353086425767447771303903232000 2 (q331 + q52 + q344) (q53 + q344) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q356
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (@HeckeWeil.Money.payRight 46768048311200490331256353086425767447771303903232000 _ _ q39 _ q236)
   have q359 := HeckeWeil.Money.payRight _ _ _ q240 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q358)
   have q360 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q357 (HeckeWeil.Money.payRight _ _ _ q53 _ q359)
   have q361 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q379 := q18 + 1 + -HeckeWeil.Money.scale 16 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q381 := HeckeWeil.Money.scale 41484288 q18
   have q382 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payLeaf 0 3768628800 q5)
   let q383 := HeckeWeil.Money.scale 3768628800 q16
   let q384 := q383 + HeckeWeil.Money.scale 1266 (log 1)
   let q385 := HeckeWeil.Money.scale 633 q6
   let q386 := HeckeWeil.Money.scale 236155285 1 + q385
   let q387 := HeckeWeil.Money.scale 633 q22
   let q388 := q387 + HeckeWeil.Money.scale 944621140 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q389 := q386 + q388
   have q390 := HeckeWeil.Money.payRight _ _ _ q389 _ (HeckeWeil.Money.payRight _ _ _ q384 _ q382)
   let q391 := HeckeWeil.Money.scale 1266 q8
   let q392 := HeckeWeil.Money.scale 1266 q11
   let q393 := HeckeWeil.Money.scale 1266 q28 + HeckeWeil.Money.scale 1266 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q394 := q391 + q392 + q393
   let q395 := HeckeWeil.Money.scale 633 q32
   let q396 := HeckeWeil.Money.scale 633 q34
   let q397 := HeckeWeil.Money.scale 3768628800 q38
   let q398 := HeckeWeil.Money.scale 633 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q397
   let q399 := q396 + q398
   let q400 := HeckeWeil.Money.scale 633 q30 + q395 + q399
   let q401 := q394 + q400
   let q402 := q384 + (q381 + HeckeWeil.Money.scale 3768628800 q5)
   have q403 := HeckeWeil.Money.payScale 37686288 100 (q389 + (q384 + (q381 + q49)) + q401) (q389 + q402 + q401) q5 (HeckeWeil.Money.payLeft _ _ _ q401 _ q390)
   have q404 := HeckeWeil.Money.payRight _ _ _ q389 _ (@HeckeWeil.Money.payRight 37686288 _ _ q384 q18 (@HeckeWeil.Money.payLeft 37686288 q381 _ q49 q18 (@HeckeWeil.Money.payLeaf 41484288 37686288 q18)))
   have q406 := HeckeWeil.Money.payLeft _ _ _ q400 _ (@HeckeWeil.Money.payLeft 1266 _ _ q393 q8 (@HeckeWeil.Money.payLeft 1266 q64 q391 q392 q8 (@HeckeWeil.Money.payLeaf 0 1266 q8)))
   let q407 := q389 + (q384 + (HeckeWeil.Money.scale 79170576 q18 + q49))
   have q408 := HeckeWeil.Money.payRight _ _ _ q389 _ (@HeckeWeil.Money.payRight 3798000 _ _ q384 q18 (@HeckeWeil.Money.payLeft 3798000 _ _ q49 q18 (@HeckeWeil.Money.payLeaf 79170576 3798000 q18)))
   let q409 := q64 + q392 + q393 + q400
   let q410 := HeckeWeil.Money.scale 82968576 q18 + q49
   let q411 := q384 + q410
   let q412 := q389 + q411
   have q413 := HeckeWeil.Money.payScale 1266 3000 (q407 + q409) (q412 + q409) q18 (HeckeWeil.Money.payLeft _ _ _ q409 _ q408)
   have q415 := HeckeWeil.Money.payLeft _ _ _ q400 _ (@HeckeWeil.Money.payLeft 1266 _ _ q393 q11 (@HeckeWeil.Money.payRight 1266 q392 _ q391 q11 (@HeckeWeil.Money.payLeaf 1266 1266 q11)))
   have q417 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1266 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 1266 q28)
   let q418 := q391 + HeckeWeil.Money.scale 2532 q11
   have q419 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q417)
   let q420 := q418 + (q82 + HeckeWeil.Money.scale 1266 (log (HeckeWeil.Money.NormLemma.qp 0 1)))
   have q421 := HeckeWeil.Money.payScale 633 2 (q412 + (q420 + q400)) (q412 + (q418 + q393 + q400)) q28 (HeckeWeil.Money.payRight _ _ _ q412 _ q419)
   have q422 := HeckeWeil.Money.payRight _ _ _ q420 _ (@HeckeWeil.Money.payLeft 633 _ _ q399 q30 (@HeckeWeil.Money.payLeft 633 _ _ q395 q30 (@HeckeWeil.Money.payLeaf 633 633 q30)))
   have q425 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 944621140 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 633 q22)
   have q426 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q386 _ q425)
   let q427 := HeckeWeil.Money.scale 1266 q30
   let q428 := q427 + q395
   let q429 := q420 + (q428 + q399)
   have q430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 236155285 1) _ (HeckeWeil.Money.payLeaf 0 633 q6)
   let q431 := HeckeWeil.Money.scale 0 q22 + HeckeWeil.Money.scale 944621140 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q432 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q431 _ q430)
   have q433 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q429 _ q432)
   have q435 := HeckeWeil.Money.payRight _ _ _ q420 _ (@HeckeWeil.Money.payLeft 633 _ q428 q399 q32 (@HeckeWeil.Money.payRight 633 q103 q395 q427 q32 (@HeckeWeil.Money.payLeaf 0 633 q32)))
   let q436 := HeckeWeil.Money.scale 236155285 1 + q98
   have q437 := HeckeWeil.Money.payRight _ _ _ (q436 + q431 + q411) _ q435
   have q439 := HeckeWeil.Money.payRight _ _ _ (q436 + q388) _ (@HeckeWeil.Money.payLeft 633 q384 _ q410 _ (@HeckeWeil.Money.payRight 633 _ _ q383 _ (@HeckeWeil.Money.payLeaf 1266 633 _)))
   let q440 := q427 + q103
   let q441 := q440 + q399
   let q442 := q420 + q441
   have q444 := HeckeWeil.Money.payRight _ _ _ q383 _ (HeckeWeil.Money.payLeaf 633 1266 (log 1))
   let q445 := q436 + (q387 + HeckeWeil.Money.scale 944622406 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q446 := HeckeWeil.Money.payRight _ _ _ q445 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q444)
   have q447 := HeckeWeil.Money.payLeft _ _ _ (q383 + HeckeWeil.Money.scale 1899 (log 1) + q410) _ (@HeckeWeil.Money.payRight 1266 q388 _ q436 _ (@HeckeWeil.Money.payRight 1266 _ _ q387 _ (@HeckeWeil.Money.payLeaf 944621140 1266 _)))
   have q448 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q442 _ q447)
   have q449 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q442 _ q446) q448
   have q450 := HeckeWeil.Money.payLeaf 1266 1266 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   have q451 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q450)
   let q452 := q383 + HeckeWeil.Money.scale 633 (log 1) + q410
   let q453 := q445 + q452
   have q454 := HeckeWeil.Money.payRight _ _ _ q453 _ (HeckeWeil.Money.payLeft _ _ _ q441 _ q451)
   have q456 := HeckeWeil.Money.payRight _ _ _ q440 _ (@HeckeWeil.Money.payRight 633 _ q398 q396 _ (@HeckeWeil.Money.payLeft 633 _ _ q397 _ (@HeckeWeil.Money.payLeaf 0 633 _)))
   let q457 := q82 + HeckeWeil.Money.scale 2532 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q458 := q418 + q457
   have q459 := HeckeWeil.Money.payRight _ _ _ q453 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q456)
   have q460 := HeckeWeil.Money.payLeaf 944622406 1266 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q461 := HeckeWeil.Money.payRight _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q387 _ q460)
   let q462 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + q397
   let q463 := q396 + q462
   let q464 := q458 + (q440 + q463)
   have q465 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q452 _ q461)
   let q466 := q387 + HeckeWeil.Money.scale 944623672 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q467 := q436 + q466
   have q468 := HeckeWeil.Money.payScale 633 2 (q453 + q464) (q467 + q452 + q464) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q465
   have q469 := HeckeWeil.Money.payRight _ _ _ q467 _ (@HeckeWeil.Money.payLeft 633 _ q384 q410 _ (@HeckeWeil.Money.payRight 633 _ _ q383 _ (@HeckeWeil.Money.payLeaf 633 633 _)))
   have q470 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q468 (HeckeWeil.Money.payLeft _ _ _ q464 _ q469)
   have q474 := HeckeWeil.Money.payLeft _ _ _ q462 _ (HeckeWeil.Money.payLeaf 0 633 q34)
   have q475 := HeckeWeil.Money.payRight 633 (q168 + q462) q463 q440 q34 q474
   let q476 := q467 + q411
   have q477 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q475)
   have q478 := HeckeWeil.Money.payLeaf 0 633 (log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q479 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q397 _ q478)
   have q480 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q440 _ q479)
   have q481 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payLeaf 0 633 q32)
   let q482 := q168 + q398
   have q483 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q482 _ q481)
   have q484 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q476 _ q480) (HeckeWeil.Money.payRight _ _ _ q476 _ q483)
   have q486 := HeckeWeil.Money.payRight _ _ _ q467 _ (@HeckeWeil.Money.payLeft 3768628800 _ q384 q410 q16 (@HeckeWeil.Money.payLeft 3768628800 q204 q383 _ q16 (@HeckeWeil.Money.payLeaf 0 3768628800 q16)))
   let q487 := q428 + q482
   have q488 := HeckeWeil.Money.payLeft _ _ _ (q458 + q487) _ q486
   have q489 := HeckeWeil.Money.payRight _ _ _ q428 _ (@HeckeWeil.Money.payRight 3768628800 q398 _ q168 q38 (@HeckeWeil.Money.payRight 3768628800 q397 _ _ q38 (@HeckeWeil.Money.payLeaf 3768628800 3768628800 q38)))
   let q490 := q204 + HeckeWeil.Money.scale 1266 (log 1)
   let q491 := q490 + q410
   let q492 := q467 + q491
   have q493 := HeckeWeil.Money.payRight _ _ _ q492 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q489)
   have q495 := HeckeWeil.Money.payLeft _ _ _ q457 _ (@HeckeWeil.Money.payRight 1266 q392 _ q391 q11 (@HeckeWeil.Money.payLeaf 1266 1266 q11))
   let q496 := q428 + (q168 + (HeckeWeil.Money.scale 633 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 7537257600 q38))
   have q497 := HeckeWeil.Money.payRight _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q496 _ q495)
   have q498 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1266 _ _ q492 _ (@HeckeWeil.Money.payLeft 1266 _ _ _ _ (@HeckeWeil.Money.payRight 1266 _ q457 _ _ (HeckeWeil.Money.payRight _ _ _ q82 _ q450)))) q497
   have q500 := HeckeWeil.Money.payLeft _ _ _ q491 _ (@HeckeWeil.Money.payLeft 194670997 _ q436 q466 _ (@HeckeWeil.Money.payLeft 194670997 _ _ q98 _ (@HeckeWeil.Money.payLeaf 41484288 194670997 _)))
   let q501 := q394 + q496
   let q502 := HeckeWeil.Money.scale 41484288 1 + q98
   let q503 := q502 + q466 + q491 + q501
   have q504 := HeckeWeil.Money.payScale 28087 6931 q503 (q492 + q501) 1 (HeckeWeil.Money.payLeft _ _ _ q501 _ q500)
   have q505 := HeckeWeil.Money.payLeft _ _ _ q491 _ (@HeckeWeil.Money.payRight 280870000 q466 _ q502 _ (@HeckeWeil.Money.payRight 280870000 _ _ q387 _ (@HeckeWeil.Money.payLeaf 944623672 280870000 _)))
   let q506 := q502 + (q387 + HeckeWeil.Money.scale 1225493672 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q507 := HeckeWeil.Money.payScale 28087 10000 q503 (q506 + q491 + q501) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q501 _ q505)
   have q510 := HeckeWeil.Money.payLeft _ _ _ (q394 + q487) _ (@HeckeWeil.Money.payRight 3768628800 q491 _ q506 q5 (@HeckeWeil.Money.payRight 3768628800 q410 _ q490 q5 (@HeckeWeil.Money.payRight 3768628800 q49 _ _ q5
     (HeckeWeil.Money.payLeaf 0 3768628800 q5))))
   have q512 := HeckeWeil.Money.payLeft _ _ _ q482 _ (@HeckeWeil.Money.payLeft 633 _ q427 q395 q30 (@HeckeWeil.Money.payLeaf 633 633 q30))
   let q513 := HeckeWeil.Money.scale 82968576 q18 + HeckeWeil.Money.scale 3768628800 q5
   let q514 := q506 + (q490 + q513)
   have q515 := HeckeWeil.Money.payRight _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q512)
   have q516 := HeckeWeil.Money.payRight _ _ _ q514 _ (@HeckeWeil.Money.payRight 633 _ q400 q394 q34 (@HeckeWeil.Money.payRight 633 q482 q399 _ q34 (@HeckeWeil.Money.payLeft 633 q168 q396 q398 q34 (HeckeWeil.Money.payLeaf 0 633 q34))))
   have q518 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1266 (log 1)) _ (HeckeWeil.Money.payLeaf 0 3768628800 q16)
   have q519 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payLeft _ _ _ q513 _ q518)
   let q521 := q387 + HeckeWeil.Money.scale 1889242280 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q522 := HeckeWeil.Money.scale 0 1 + q98 + q521
   have q523 := HeckeWeil.Money.payRight _ _ _ q522 _ (@HeckeWeil.Money.payRight 41484288 _ q513 q384 q18 (@HeckeWeil.Money.payLeft 41484288 q381 _ _ q18 (@HeckeWeil.Money.payLeaf 41484288 41484288 q18)))
   let q524 := q384 + q513
   have q525 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payLeft 41484288 _ q502 q521 _ (@HeckeWeil.Money.payLeft 41484288 _ _ q98 _ (@HeckeWeil.Money.payLeaf 0 41484288 _)))
   have q526 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q523) (HeckeWeil.Money.payLeft _ _ _ q401 _ q525)
   have q527 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 663748608 _ q521 q502 _ (@HeckeWeil.Money.payRight 663748608 _ _ q387 _ (@HeckeWeil.Money.payLeaf 1225493672 663748608 _)))
   let q528 := q506 + q524 + q401
   have q529 := HeckeWeil.Money.payScale 41484288 16 q528 (q502 + q521 + q524 + q401) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q401 _ q527)
   have q530 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q526 (HeckeWeil.Money.payNeg _ _ _ _ q529)
   have q531 := HeckeWeil.Money.payScale 633 65536 (q522 + q402 + q401) q528 q379 q530
   have q532 := HeckeWeil.Money.payLeft _ _ _ q401 _ (@HeckeWeil.Money.payLeft 633 q522 _ q402 q6 (@HeckeWeil.Money.payLeft 633 _ _ q521 q6 (@HeckeWeil.Money.payRight 633 q98 q385 _ q6 (HeckeWeil.Money.payLeaf 0 633 q6))))
   have q533 := HeckeWeil.Money.payLeaf 944621140 944621140 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q534 := HeckeWeil.Money.scale 0 1 + q385
   have q535 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q387 _ q533)
   have q536 := HeckeWeil.Money.payLeft _ _ _ q401 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q535)
   have q537 := HeckeWeil.Money.payScale 236155285 4 (q534 + q388 + q402 + q401) (q534 + q521 + q402 + q401) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q536
   have q538 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeaf 0 236155285 1)
   have q539 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q538)
   have q545 := fun (q362 : q18 = HeckeWeil.Money.scale 100 q5) (q363 : q8 = HeckeWeil.Money.scale 3000 q18) (q364 : q11 = -q8) (q365 : q30 = HeckeWeil.Money.scale 2 q28) (q366 : q22 = q22) (q367 : q32 = q22) (q368 : log 1 = 0) (q369 : log
     (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (HeckeWeil.Money.NormLemma.qp 1 0)) (q370 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q371 : q34 = log
     (HeckeWeil.Money.NormLemma.qp 3 0) + q32) (q372 : q38 = q16) (q373 : q28 = log (HeckeWeil.Money.NormLemma.qp 0 1) + q11) (q374 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q375 : q38 ≤ q5) (q376 : q30 < q34) (q377 : 0 < q16) (q378 : HeckeWeil.Money.scale 65536 q379 ≤ q6) => have q405 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q403 (HeckeWeil.Money.payLeft _ _ _ q401 _ q404)
     (HeckeWeil.Money.flipEq _ _ q362) :); have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q407 _ q406) q413 (HeckeWeil.Money.weakenEq _ _ q363) :); have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payNeg 1266 _ _ q8 (@HeckeWeil.Money.payRight 1266 q409 q401 q412 q8 q406)) (HeckeWeil.Money.payRight _ _ _ q412 _ q415) (@HeckeWeil.Money.flipEq q11 _ q364) :); have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q421
     (HeckeWeil.Money.payRight _ _ _ q412 _ q422) (@HeckeWeil.Money.flipEq q30 _ q365) :); have q424 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q405 q414) (HeckeWeil.Money.stepLL _ _ _ q416 q423) :);
     have q434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q429 _ q426) q433 (HeckeWeil.Money.weakenEq _ _ q366) :); have q438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q437 (@HeckeWeil.Money.payLeft 633 _ _ _ q22
     (@HeckeWeil.Money.payLeft 633 _ _ q411 q22 (@HeckeWeil.Money.payRight 633 q431 q388 q436 q22 q425))) (HeckeWeil.Money.weakenEq _ _ q367) :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 633 _)
     (HeckeWeil.Money.payLeft _ _ _ q442 _ q439) (HeckeWeil.Money.flipEq _ _ q368) :); have q455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 q454 (@HeckeWeil.Money.flipEq _ _ q369) :);
     have q471 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q459 q470 (@HeckeWeil.Money.weakenEq _ _ q370) :); have q472 := (HeckeWeil.Money.stepLL _ _ _ q443 (HeckeWeil.Money.stepLL _ _ _ q455 q471) :); have q473 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q434 q438) q472 :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q484 (@HeckeWeil.Money.weakenEq q34 _ q371) :); have q494 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q493
     (HeckeWeil.Money.flipEq _ _ q372) :); have q499 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q498 (@HeckeWeil.Money.payRight 1266 _ _ q492 q28 (@HeckeWeil.Money.payLeft 1266 _ q394 q496 q28 (@HeckeWeil.Money.payRight 1266 _ q393 _ q28 q417)))
     (@HeckeWeil.Money.flipEq q28 _ q373) :); have q508 := (HeckeWeil.Money.stepLT _ _ _ q499 (HeckeWeil.Money.payLt _ _ _ _ _ _ q504 q507 q374) :); have q509 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q485 q494) q508 :); have q511 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3768628800 _ q501 _ q38 (@HeckeWeil.Money.payRight 3768628800 q487 q496 q394 q38 q489)) q510 q375 :);
     have q517 := (HeckeWeil.Money.stepLT _ _ _ q511 (HeckeWeil.Money.payLt _ _ _ _ _ _ q515 q516 q376) :); have q520 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3768628800 _)
     (HeckeWeil.Money.payLeft _ _ _ q401 _ q519) q377 :); have q544 := (fun (q380 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q540 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q537
     (HeckeWeil.Money.payLeft _ _ _ q401 _ q539) q380 :); have q541 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q531 q532 q378) q540 :); have q542 := (HeckeWeil.Money.stepTT _ _ _ q517
     (HeckeWeil.Money.stepTT _ _ _ q520 q541) :); have q543 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q424 q473) (HeckeWeil.Money.stepTT _ _ _ q509 q542) :); (HeckeWeil.Money.crash _ q543 :) :);
     (HeckeWeil.Money.refuteLt _ _ q544 :)
   have q546 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q6) 16 (HeckeWeil.Money.DB.evenPos _ 100 q228)
   have q550 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 20 _ q197 q29 q30 (@HeckeWeil.Money.payLeft 20 q31 q88 _ q30 (@HeckeWeil.Money.payLeaf 20 20 q30)))
   have q551 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeaf 0 20 q34)
   have q552 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q551)
   have q553 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q552)
   have q559 := fun (q1 : ¬q3 ≤ (δ p / 2) ^ 2) => have q193 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q192 q1) :); have q194 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q27 1) q193 :);
     have q195 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q194) :); have q235 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q172 q195) q234 :); have q547 := (HeckeWeil.Money.protectCut _ q545
     (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog q6 3000) (log_inv q7) (HeckeWeil.Money.DB.powLog q27 2) (HeckeWeil.Money.NormLemma.rr q22) (log_exp q22) log_one (HeckeWeil.Money.LogConst.ratLog 0 1)
     (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.DB.mulLogP _ _ q194) (HeckeWeil.Money.DB.rpLog _ _ _ q207 q208) (HeckeWeil.Money.DB.mulLogP _ _ q231) HeckeWeil.Money.LogConst.lower q303
     (@HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.evenPos q27 2 q231) q193) q264 q546 :); have q548 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q361 2) HeckeWeil.Money.DB.onePos q547 :); have q549 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q344 _ q352) q360 q548 :);
     have q554 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q53 _ q550) q553 (@HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.evenPos q27 2 q231) q193) :); have q555 := (HeckeWeil.Money.stepLT _ _ _ q349
     (HeckeWeil.Money.stepLT _ _ _ q549 q554) :); have q556 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q298 q327) q555 :); have q557 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q235 q293) q556 :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q163 q557) :)
   exact Classical.byContradiction q559)

lemma Regular.dist_mesh (h : Regular p x) : dist x (mesh p x) ≤ δ p := by
  rw [dist_comm]
  have dc : dist (mesh p x) x ≤ dist ((grid p).round x) x := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [mesh, dist_sq_shift, h.norm, h.center]
    nlinarith
  have k := (grid p).dist_round_clip x
  rw [(grid_spec p).1, (grid_spec p).2.1, h.norm, sqrt_one, one_mul] at k
  exact dc.trans ((dist_triangle_right ..).trans ((add_le_add
    (k.trans (grid_spec p).2.2) h.clip_dist).trans_eq (add_halves _)))

lemma Regular.cost_mesh (h : Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p * w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p * w^2) := by
  have l : len x = len (mesh p x) := h.center.trans (mesh_len p h.norm x).symm
  have cap := mesh_cap p h.norm x
  have f := h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g : 0 ≤ shift (mesh p x) (p.P^2) := by
    refine le_trans ?_ (shift_le_shift cap.1 (le_refl (p.P^2)))
    rw [anchor, shift_shift, neg_add_cancel, shift_zero]
  have g' := (Bnd.of_le h.norm one_pos g).trans h.upper
  filter_upwards [f.eventually g' h.norm l (δ_pos p) h.dist_mesh,
    g'.eventually f h.norm l.symm (δ_pos p) ((dist_comm ..).trans_le h.dist_mesh)]
    with w h₁ h₂ hw using ⟨h₁ hw, h₂ hw⟩

end OAI.NumberTheory.ShaFiniteness.Edge
