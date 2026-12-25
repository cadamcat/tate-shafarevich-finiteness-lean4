-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Line

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

theorem vector (g : Gain) (s) {x} (h : |x| ≤ (cap : ℤˢ)) :
    (stepGain g x).val * sign (turn s x) = sign s * (g.val*x) := by
  rw [stepGain_val _ h]
  simp [turn,side,val_entr h]
  split
  · rw [sign_rev,abs_of_neg (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q2 : (Hy ℝ) := hintCast x
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q7 := Tropic.Op.sub q4 (hintCast 0) q2
                                 have q8 := Tropic.X.Map.strict q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 x
                                 have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Tropic.Op.aliasEq q4 (hintCast 0) (Tropic.Step.zero q4) Cash.NSARules.int_zero
                                 have q12 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                 have q13 := Tropic.X.NF.scale q4 (Tropic.Step.zero q4) (hintCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q11 rfl q12
                                 have q14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hintCast 0) q2) q13 (Tropic.X.NF.atom q4 q2) q14
                                 have q18 := fun (q6 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 q2) => have q9 := (Tropic.X.D.small q4 false q7 true q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                   (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q2) q6 :); have q16 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q9 q10) q15 :);
                                   (@Iff.mp _ (¬Tropic.Good q4 true true q7) q8 qi1 (Tropic.Step.of_zero _ _ true q16) :)
                                 have q21 := fun (q19 : Tropic.Good q4 false false q7) => @Iff.mp _ (¬Tropic.Good q4 true true q7) q8 qi1 (Tropic.Step.of_zero _ _ true q19)
                                 have q24 := fun (q22 : ¬Tropic.Good q4 true false q7) => @Iff.mp _ (¬Tropic.Good q4 true true q7) q8 qi1 (Tropic.Step.sign_cover _ _ q22)
                                 have q25 := Tropic.X.D.good _ _ q2 _ _ _ q15 (Classical.byContradiction q24)
                                 have q26 := Tropic.X.D.doneNeg _ _ _ _ _ q25 (Tropic.X.NF.atom q4 q2) q14
                                 have q28 := fun (q5 : Tropic.Good q4 true false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q5 q26)
                                 have q29 := @Iff.mpr (q2 < 0) (¬Tropic.Good q4 true false q2) (Tropic.Op.ltNot q4 q2 (Tropic.Step.zero q4)) q28
                                 exact Classical.byContradiction (fun (q1 : ¬q2 < 0) => q1 q29)))]; ring
  · rw [abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           have q6 := fun (q2 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 (hintCast 0) (hintCast x))) => Iff.mp (Iff.refl (¬x < 0)) qi1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ x) q2)
                           have q7 := Tropic.Op.aliasEq q4 (hintCast 0) (Tropic.Step.zero q4) Cash.NSARules.int_zero
                           have q8 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                           have q9 := Tropic.X.NF.scale q4 (Tropic.Step.zero q4) (hintCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q7 rfl q8
                           have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hintCast x) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q11 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hintCast 0) (hintCast x)) q9 (Tropic.X.NF.atom q4 (hintCast x)) q10
                           have q12 := Tropic.X.D.good _ _ (hintCast x) _ _ _ q11 (Classical.byContradiction q6)
                           have q13 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q12 q10) (Tropic.X.NF.atom q4 (hintCast x))
                           have q14 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hintCast x))) => q1 q13
                           exact Classical.byContradiction q14))]; ring

namespace Deck
variable {d : Deck E}
variable {g h : Gain} {u v w : Weights} {s t : Bit} {Z : E.Ray}

theorem cell_pair (g : Gain) (s i) (ok : Valid v) (z : d.bay.Cal Z) :
    (d.cell g v s i).pair Z =ₐ[peak G]
      G.res (sign s * (g.val * v i)) * (d.X (ipair live i) plus).pair Z := by
  unfold cell; rw [Gain.pair,←vector _ _ (ok i)]
  have e := (d.X_beam (ipair live i) plus).splits z
  rw [rev_plus, Ray.Splits, Ray.pair_comm Z, Ray.pair_comm Z] at e
  rcases signs (turn s (v i)) with k|k
  · rw [k,sign_plus,mul_one]; (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               let q2 := stepGain g (ieval v i)
                               let q3 := Ray.pair (X d (ipair live i) plus) Z
                               let q4 := cash q2 G * q3
                               let q5 := Scale.res G q2.val * q3
                               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                               let q10 := Q 509000000
                               let q11 := Tropic.Step.zero q9
                               have q13 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q11 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q7)
                               have q14 := Tropic.Step.cmp_link q9 (Scale.v polish) q10 (Tropic.Step.one q9) (@And.right _ _ (@QS_cmp _)) q13
                               have q15 := Tropic.Op.subRow q9 (Scale.v polish) (Scale.v polish)
                               have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.v polish) (nat_lit 1)
                                 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
                               have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ q15 (Tropic.X.NF.atom q9 (Scale.v polish)) (Tropic.X.NF.atom q9 (Scale.v polish)) q16
                               have q18 := Tropic.Op.eqSub q9 (Scale.v polish) (Scale.v polish)
                               have q19 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Scale.v polish) (Scale.v polish))) q18 rfl
                               have q20 := Tropic.X.D.good _ _ q11 _ _ _ q17 (Tropic.Step.of_zero _ _ false q19)
                               let q21 := Scale.R.val q4 - Scale.R.val q5
                               have q22 := Tropic.X.D.good _ _ q21 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Eq.refl (Hy ℝ) q11) (Tropic.X.D.donePos _ _ _ _ q20 rfl)
                               let q23 := Scale.R.val (Scale.res G q2.val)
                               let q24 := Scale.R.val q3
                               let q25 := Scale.R.val (cash q2 G) * q24
                               let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                               let q27 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) q26)
                               have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q26
                               have q29 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q23 _ _ _ 1 q28
                               have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                               have q31 := Tropic.X.NF.mul q9 q23 q24 q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q26) q27 (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q9 q23) (Tropic.X.NF.atom q9 q24) q30
                               have q32 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q27
                               have q33 := Tropic.X.NF.sub q9 q25 q25 q21 q27 q27 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Tropic.Op.subRow q9 _ _) q31 q31 q32
                               have q34 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
                               have q35 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q9 _ q11 _ _ _ q17 (@Tropic.Step.of_zero q9 _ _ q19)) q34
                               have q36 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q35 rfl q34
                               have q37 := Tropic.X.D.good _ _ q21 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Eq.refl (Hy ℝ) q11) q36
                               have q38 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q37 q34) q33 q34
                               have q39 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q22 q33) q38
                               have q41 := fun (q6 : Grow (peak G) 1 (q4 - q5)) => Tropic.Step.cmp_link _ _ _ _ (@Iff.mp _ _ (@RTrop.grow G _ _ _) q6) q14 q39
                               have q42 := fun (q1 : ¬AlmostEq (peak G) q4 q5) => q1 (Iff.mpr (@Iff.refl _) q41)
                               exact Classical.byContradiction q42)
  · rw [k,sign_minus,mul_neg_one]; (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q2 := stepGain g (ieval v i)
                                    let q3 := Ray.pair (X d (ipair live i) minus) Z
                                    let q4 := cash q2 G * q3
                                    let q5 := q2.val
                                    let q6 := -q5
                                    let q7 := Scale.res G q6
                                    let q8 := Ray.pair (X d (ipair live i) plus) Z
                                    let q9 := q7 * q8
                                    have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                    let q13 := Tropic.Step.two q12
                                    let q14 := Scale.R.val q4 - Scale.R.val q9
                                    let q15 := Scale.R.val q8
                                    let q16 := Scale.R.val q3
                                    let q17 := q15 + q16
                                    let q18 := Scale.R.val (Scale.res G q5)
                                    let q19 := q5 - q18
                                    let q20 := Tropic.Op.mul q12 q17 q19
                                    let q23 := Scale.v polish
                                    let q24 := Scale.R.val (Scale.res G q23)
                                    let q25 := Tropic.Step.one q12
                                    let q28 := Q 509000000
                                    have q30 := fun (q27 : Tropic.Good q12 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q12 true true q28) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q28) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q12 q28 true q27)
                                    have q31 := Tropic.Step.cmp_link q12 q23 q28 q25 (@And.right _ _ (@QS_cmp _)) q30
                                    let q32 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                                    have q33 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q32
                                    have q34 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q18 _ _ _ 1 q33
                                    have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
                                    let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                                    have q37 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q36
                                    have q38 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q18 _ _ _ 1 q37
                                    have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
                                    let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q18 (nat_lit 1) q32
                                    let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q18 (nat_lit 1) q36
                                    let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q41
                                    have q43 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q40) q42
                                    have q44 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q35 q39 q43
                                    let q45 := Tropic.Op.mul q12 q18 q17
                                    let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q32
                                    let q47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q36
                                    let q48 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q46 q47
                                    have q49 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q46 q47
                                    have q50 := Tropic.X.NF.add q12 q15 q16 q17 q46 q47 q48 (@Eq.refl (Hy ℝ) q17) (Tropic.X.NF.atom q12 q15) (Tropic.X.NF.atom q12 q16) q49
                                    have q51 := Tropic.X.NF.mul _ q18 q17 q45 _ _ _ (@Eq.refl (Hy ℝ) q45) (Tropic.X.NF.atom q12 q18) q50 q44
                                    have q53 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                    have q54 := @Iff.mp _ (¬Tropic.Cmp q12 q28 (Q 510000000) q25) (@Iff.refl _) (Q_gap q53)
                                    let q55 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q8 + q3)) (@Scale.R.val G 0)
                                    let q56 := Scale.R.val (cash q2 G) * q16
                                    let q57 := Tropic.Op.mul q12 q16 q19
                                    let q58 := Tropic.Step.cost q12 q23
                                    let q59 := Tropic.Op.mul q12 q17 q5
                                    let q60 := q23 - q24
                                    let q61 := Scale.R.val q7
                                    let q62 := q6 - q61
                                    let q63 := Tropic.Op.mul q12 q15 q62
                                    have q64 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                           (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                           q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) 1 (Q 510000000) 27 rfl rfl
                                    have q65 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                           (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                           q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) 0 q25 27 rfl rfl
                                    let q66 := Tropic.Mag.join q12 q13 q24
                                    let q67 := Tropic.Mag.join q12 q66 (Scale.v G)
                                    have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q67)
                                    have q69 := Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ q65 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54) q68
                                    have q70 := @Iff.mp _ (¬Tropic.Cmp q12 q13 (Q 510000000) q25) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                    have q71 := Tropic.checked q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                        (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                        q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 27 1))))) 27 rfl rfl
                                    have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q64 q70 q31 _ q69 q71
                                    have q75 := fun (q73 : Tropic.Cmp q12 q24 q25 q55) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q73)
                                    have q77 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q48
                                    have q78 := Tropic.X.NF.sub q12 q17 (Tropic.Step.zero q12) q55 q48 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q48 (Tropic.Op.subRow q12 q17 (Tropic.Step.zero q12)) q50 (@Eq.refl (Hy ℝ)
                                      (Tropic.Step.zero q12)) q77
                                    have q87 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                           (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                           q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) 2 q55 27 rfl rfl
                                    have q90 := Tropic.checked q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                        (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                        q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 27 0))))) 27 rfl rfl
                                    have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q64 q70 q31 _ (@Tropic.Mag.weak q12 _ _ _ _ _ q64 q25 _ q65 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.rightMark q12 _ q13 _
                                      (@Tropic.Mag.rootMark q12 _))) q71
                                    have q95 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q13 q28) (Scale.v G))
                                    have q96 := Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ q65 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.rightMark _ _ _ _ q95)
                                    have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q64 q70 q31 _ q96 q71
                                    have q98 := Tropic.Mag.joinOut _ _ _ _ q97 (@Tropic.Mag.forceOut q12 _ _ q28 q25 _ q65 _ _ q64 q54 q31 _ q96 q71)
                                    have q102 := fun (q100 : Tropic.Good q12 false false q58) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q100)
                                    have q107 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 15 q28 27 rfl rfl
                                    have q108 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q28 q25) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                    have q109 := Tropic.checked q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                         (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h =>
                                                                         q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                                      (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20
                                      (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 27 15))))) 27 rfl rfl
                                    have q111 := fun (q99 : Tropic.Cmp q12 q13 q58 q25) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) _ _ q65 q99 q102 (Tropic.Mag.rootMark q12 q13) :);
                                      have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q13 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ q103 :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) _ q104 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 15 q28 27 rfl rfl) _ _ q65 (@And.right _ _ (@QS_cmp _)) q30 q105 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q107 q108 q31 _ q106 q109 :);
                                      (Tropic.Mag.finish _ _ q110 :)
                                    have q112 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q111) q102
                                    have q113 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) _ _ q65 (@And.left _ _ (@QS_cmp _)) q112 (@Tropic.Mag.rightMark q12 _ q13 q28 (@Tropic.Mag.leftMark q12 _ _ _ q95))
                                    have q114 := Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q12 _ _ q13 q58 _ (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) q23 _ (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl)
                                      (Tropic.Step.cost_ub _ _ q111) q102 (@Tropic.Mag.leftMark q12 _ q13 q28 (@Tropic.Mag.leftMark q12 _ _ _ q95)))
                                    have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ q114
                                    have q116 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) _ q115 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true))
                                    have q120 := fun (q94 : ¬Tropic.Cmp q12 (Scale.v G) q5 q25) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 14 q5 27 rfl rfl) _ _ q65 (@And.right _ _ (@cost q2))
                                      (Tropic.Step.cmp_z _ _ _ _ q94) q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ (@Tropic.spot_intro q12 _ 14 q5 27 rfl rfl) q94 q31 _ q117 (@Tropic.checked q12 _ _ 27 rfl
                                      (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q118) :)
                                    let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                                    let q123 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q122
                                    have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q127 := Tropic.X.NF.sub _ (Tropic.Step.zero q12) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q5) rfl (Tropic.X.NF.atom q12 q5) q126
                                    have q129 := Tropic.X.D.good q12 true q6 false q5 q123 (Tropic.X.NF.atom q12 q5) (@And.left _ _ (@cost q2))
                                    have q137 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 23 q6 27 rfl rfl
                                    have q138 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 14 q5 27 rfl rfl
                                    let q139 := Tropic.Mag.join q12 q13 (Scale.v G)
                                    have q140 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q139)
                                    have q144 := fun (q92 : ¬Tropic.Cmp q12 (Scale.v G) q6 q25) => have q131 := (fun (q121 : Tropic.Good q12 false false q5) => have q124 := (Tropic.X.D.good q12 true q6 true q5 q123 (Tropic.X.NF.atom q12 q5)
                                      (Tropic.Step.of_zero q12 q5 true q121) :); have q128 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q124 q125) q127 :); have q130 := (Tropic.Step.sign_zero _ _ q128
                                      (Tropic.X.D.doneNeg _ _ _ _ _ q129 q127 q125) :); (Tropic.Step.cmp_z _ _ _ _ q92 q130 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 14 q5 27 rfl rfl) _ _ q65
                                      (Classical.byContradiction q120) q131 (@Tropic.Mag.rightMark q12 _ q13 _ (@Tropic.Mag.rootMark q12 _)) :); have q136 := (fun (q133 : ¬Tropic.Cmp q12 q13 q6 q5) =>
                                      have q134 := (Tropic.X.D.small q12 false q6 true q5 q123 (Tropic.X.NF.atom q12 q5) q133 :); have q135 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q134 q125) q127 :);
                                      (Tropic.Step.cmp_z _ _ _ _ q92 q135 :) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q137 _ _ q138 (Classical.byContradiction q136) (Tropic.Step.cmp_z _ _ _ _ q92) q140 :);
                                      have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ (@Tropic.spot_intro q12 _ 23 q6 27 rfl rfl) q92 q31 _ (Tropic.Mag.plus _ _ _ _ q132 _ q141) (@Tropic.checked q12 _ _ 27 rfl
                                      (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q142) :)
                                    have q145 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q144)
                                    have q146 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q25 q62) (@Iff.refl _) q145
                                    have q149 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q122
                                    have q150 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q16 _ _ _ 1 q149
                                    have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
                                    have q152 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q12) q36
                                    have q153 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q18 _ _ _ 1 q152
                                    have q154 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q153 rfl
                                    let q155 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q16 (nat_lit 1) q122)
                                    let q156 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q41
                                    have q157 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q155 q156
                                    have q158 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q151 q154 q157
                                    have q159 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q123
                                    let q160 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                                    have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q162 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q161 q159
                                    have q163 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q5 q18) (Tropic.X.NF.atom q12 q5) (Tropic.X.NF.atom q12 q18) q162
                                    have q164 := Tropic.X.NF.mul _ q16 q19 q57 _ _ _ (@Eq.refl (Hy ℝ) q57) (Tropic.X.NF.atom q12 q16) q163 q158
                                    have q176 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 7 q18 27 rfl rfl
                                    have q177 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 8 q16 27 rfl rfl
                                    have q178 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 9 q56 27 rfl rfl
                                    have q186 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q67)
                                    have q187 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 4 q14 27 rfl rfl
                                    have q188 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 10 q45 27 rfl rfl
                                    have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12))
                                    have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q16 (nat_lit 1) q122) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q198 q196 q197
                                    have q201 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q12) q32
                                    have q202 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q61 _ _ _ 1 q201
                                    have q203 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q202 rfl
                                    have q204 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q15 _ _ _ 1 q149
                                    have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q204 rfl
                                    let q206 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q61 (nat_lit 1) q32
                                    let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q206
                                    let q208 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q15 (nat_lit 1) q122
                                    have q209 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q207 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q208)
                                    have q210 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q203 q205 q209
                                    let q211 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                                    have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q211 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q122)
                                    have q214 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q212 q213
                                    have q215 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q6 q61) q127 (Tropic.X.NF.atom q12 q61) q214
                                    have q216 := Tropic.X.NF.mul _ q15 q62 q63 _ _ _ (@Eq.refl (Hy ℝ) q63) (Tropic.X.NF.atom q12 q15) q215 q210
                                    have q222 := fun (q220 : ¬Tropic.Cmp q12 (Scale.v G) q23 q25) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q12 _ _ _ q98 (@Tropic.Mag.forceOut q12 _ _ _ q25 _ q65 q23 _
                                      (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) q220 q31 _ q113 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true))))
                                    have q223 := Tropic.Op.impApp _ _ (@Scale.res_approx G q23) (Classical.byContradiction q222)
                                    have q224 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q25 q60) (@Iff.refl _) q223
                                    have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q139 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ (@Tropic.Mag.scaleLB q12 _ q139 q23 _
                                      (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl))
                                    have q229 := fun (q219 : Tropic.Cmp q12 q13 q23 q60) => have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.plus q12 _ q139 _ (@Tropic.Mag.weak q12 _ q139 q13 q58 _
                                      (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) q23 _ (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) (Tropic.Step.cost_ub _ _ q111) q102 q140) _ (@Tropic.Mag.weak q12 _ q139 q13 q23 _
                                      (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) q60 _ (@Tropic.spot_intro q12 _ 19 q60 27 rfl rfl) q219 q112 q140)) :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 19 q60 27 rfl rfl) _ _ q65 q224 (Tropic.Step.cmp_link _ _ _ _ q219 q112) _ q226 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :);
                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q227) :)
                                    have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q231 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 1) (@Cash.Proof.eps
                                      (Hy ℝ) (Tropic.X.NF.setup q12))))
                                    have q232 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q230 q231
                                    have q233 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q23 q24) (Tropic.X.NF.atom q12 q23) (Tropic.X.NF.atom q12 q24) q232
                                    have q234 := Tropic.X.D.small q12 false q23 false q60 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                      (Tropic.X.NF.setup q12) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                      (Tropic.X.NF.setup q12) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))))) q233 q229
                                    have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q237 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q236 q231
                                    have q240 := fun (q218 : ¬Tropic.Cmp q12 q13 q23 q24) => have q235 := (Tropic.X.D.small q12 false q23 false q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                      (Tropic.X.NF.setup q12) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))) (Tropic.X.NF.atom q12 q24) q218 :); have q238 := (Tropic.X.D.donePos _ _ _ _
                                      (Tropic.X.D.plus _ _ _ _ _ _ q235 q234 q237) (Tropic.X.NF.atom q12 q23) :); (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q111) q102 q238 :)
                                    have q241 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q240) q112
                                    have q242 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q66)
                                    have q243 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 17 q24 27 rfl rfl
                                    have q244 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) 16
                                      (Tropic.Step.cost q12 q24) 27 rfl rfl
                                    have q245 := Tropic.Mag.weak _ _ _ q13 _ _ q243 _ _ q244 (Tropic.Step.cost_lb q12 q24) q241 q242
                                    have q246 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 _ q66 q24 _ (@Tropic.spot_intro q12 _ 16 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 q66 q13 q24 (@Tropic.Mag.rootMark q12 q66))) _ q245
                                    have q247 := Tropic.Mag.plus _ _ _ _ q246 _ (@Tropic.Mag.plus q12 _ q66 _ (@Tropic.Mag.weak q12 _ q66 q13 q58 _ (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) q23 _
                                      (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) (Tropic.Step.cost_ub _ _ q111) q102 q242) _ (@Tropic.Mag.weak q12 _ q66 q13 q23 _ (@Tropic.spot_intro q12 _ 13 q23 27 rfl rfl) q24 _ q243
                                      (Classical.byContradiction q240) q112 q242))
                                    have q248 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 _ 12 q58 27 rfl rfl) _ q247 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true))
                                    have q249 := Tropic.Mag.weak _ _ _ _ _ _ q107 _ _ q65 (@And.right _ _ (@QS_cmp _)) q30 q248
                                    have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q107 q108 q31 _ q249 q109
                                    let q261 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q155 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q208)
                                    have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
                                    have q263 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q208) q155
                                    have q264 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q262 q151 q263
                                    have q265 := Tropic.X.NF.mul q12 q17 q5 q59 q48 q123 q261 (@Eq.refl (Hy ℝ) q59) q50 (Tropic.X.NF.atom q12 q5) q264
                                    have q266 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q155 q207
                                    have q267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q268 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q155
                                    have q269 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q267 q268
                                    have q270 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q269 q266
                                    have q272 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q42 q207
                                    have q273 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q42
                                    have q274 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q16 (nat_lit 1) q122) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q275 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q274 q273
                                    have q276 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q275 q272
                                    let q277 := q61 * q15
                                    let q278 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q206
                                    let q279 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q160
                                    have q280 := Tropic.X.NF.mul q12 q18 q16 q56 q279 q47 q42 rfl (Tropic.X.NF.atom q12 q18) (Tropic.X.NF.atom q12 q16) q39
                                    have q281 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q61 _ _ _ 1 q33
                                    have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
                                    have q283 := Tropic.X.NF.mul q12 q61 q15 q277 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q211) q46 q278 rfl (Tropic.X.NF.atom q12 q61) (Tropic.X.NF.atom q12 q15) q282
                                    have q284 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q285 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q42
                                    have q286 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q284 q285
                                    have q287 := Tropic.X.NF.sub q12 q56 q277 q14 q42 q278 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q42 q207) (Tropic.Op.subRow q12 q56 q277) q280 q283 q286
                                    have q296 := Tropic.spot_intro q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h =>
                                      q6)))) }) 21 q15 27 rfl rfl
                                    have q310 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q139)
                                    have q321 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q41 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) q41)
                                    have q323 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q321 q322
                                    have q324 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q16 (nat_lit 1) q122))
                                      (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q40) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) q41))
                                    have q325 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q323 q324
                                    have q327 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q18 _ _ _ 1 q201
                                    have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q327 rfl
                                    have q329 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q40) q156
                                    have q330 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q328 q154 q329
                                    have q331 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q261 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q40) q156)
                                    have q332 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q264 q330 q331
                                    have q333 := Tropic.X.NF.mul _ q17 _ q20 _ _ _ rfl q50 q163 q332
                                    have q348 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q349 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q348 q268
                                    have q350 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q155 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q40) q156)
                                    have q351 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q349 q350
                                    have q352 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q155 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ)
                                      (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q40) q156)) q207
                                    have q353 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q351 q352
                                    have q355 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q356 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q41 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q357 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q355 q356 q273
                                    have q358 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q274 q357 q273
                                    have q359 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q358 q272
                                    have q380 := fun (q1 : ¬AlmostEq (peak G) q4 q9) => have q22 := (fun (q21 : ¬Grow (peak G) 1 (q4 - q9)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (@Iff.mp _ (Tropic.Cmp q12 q24 q25 q14)
                                      (@RTrop.grow G _ _ _) (Classical.byContradiction q22) :); have q182 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q12 _ q67 q24 q25 _ q65 q14 _ (@Tropic.spot_intro q12 _ 4 q14 27 rfl rfl) q26 q31
                                      (@Tropic.Mag.rightMark q12 q67 q13 q24 (@Tropic.Mag.leftMark q12 q67 q66 _ (Tropic.Mag.rootMark q12 q67)))) 2 :); have q292 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q67 _
                                      (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ (@Tropic.Mag.weak q12 _ q67 q24 q25 _ q65 q14 _ q187 q26 q31 (@Tropic.Mag.rightMark q12 q67 q13 q24 q186)) :); have q302 := (fun
                                      (q52 : Tropic.Cmp q12 q13 q14 q45) => have q82 := (fun (q76 : ¬Tropic.Cmp q12 q13 q17 q55) => have q79 := (Tropic.X.D.small q12 false q17 false q55 q48 q78 q76 :);
                                      have q80 := (Tropic.Step.prod_right q12 q18 q17 q45 rfl (Tropic.X.D.donePos _ _ _ _ q79 q50) :); (Tropic.Step.cmp_link _ _ _ _ q52 (Tropic.Step.cmp_link _ _ _ _ q26 q31) q80 :) :); have q85 := (fun
                                      (q83 : Tropic.Good q12 false false q17) => Tropic.Step.cmp_link _ _ _ _ q52 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_right q12 q18 q17 q45 rfl q83) :);
                                      have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q85 :); have q88 := (Tropic.X.G.lower q12 (XRTrop.residue G) q55 (XRTrop.val G (q8 + q3 - 0)) (@Eq.refl Bool true) q86 :);
                                      have q89 := (Tropic.Mag.weak q12 ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55))
                                                                            (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7
                                                                            (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56) (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14
                                      (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24)))
                                      (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62)) (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) q67
                                      (Scale.v G) q25 (Tropic.Pack.spot (Nat.pow 27 0)) q65 q55 (Tropic.Pack.spot (Nat.pow 27 2)) q87 q88 q31 q68 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _ q65 q75 q86 _ q89 q90 :);
                                      have q171 := (fun (q169 : Tropic.Good q12 false false q18) => Tropic.Step.cmp_link _ _ _ _ q52 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_left q12 q18 q17 q45 rfl q169) :);
                                      have q189 := (Tropic.Mag.weak _ _ _ _ _ _ q187 _ _ q188 q52 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Mag.leftMark _ _ _ _ q186) :); have q195 := (fun (q165 : Tropic.Cmp q12 q13 q14 q57) =>
                                      have q168 := (fun (q166 : Tropic.Good q12 false false q19) => Tropic.Step.cmp_link _ _ _ _ q165 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_right q12 q16 q19 q57 rfl q166) :);
                                      have q174 := (fun (q172 : Tropic.Good q12 false false q16) => Tropic.Step.cmp_link _ _ _ _ q165 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_left q12 q16 q19 q57 rfl q172) :);
                                      have q175 := (Tropic.Step.prod_nz q12 q18 q16 q56 rfl q171 q174 :); have q179 := (Tropic.Mag.ofMul _ _ _ _ q176 _ _ q177 _ _ q178 (@Eq.refl (Hy ℝ) q56) q175 :); have q180 := (Tropic.Mag.ofUnit _ _ q67 _
                                      (Tropic.Mag.negUnit _ _ _ q179) :); have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q67 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ q180 :);
                                      have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q12 _ q67 q24 q55 _ q87 q25 _ q65 q75 q86) _ (@Tropic.Mag.weak q12 _ q67 _ q56 _ q178 q25 _ q65 (@Tropic.X.G.upper q12 _ q56 (@XRTrop.val G q4)
                                      (@Eq.refl Bool true)) q175 q68) :); have q184 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q182 _ q183) :); have q185 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q67 _
                                      (@Tropic.Mag.ofMul q12 _ q18 _ q176 q17 _ (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl (Hy ℝ) q17) rfl) q45 _ (@Tropic.spot_intro q12 _ 10 q45 27 (@Eq.refl (Hy ℝ) q45) rfl) (@Eq.refl (Hy ℝ) q45)
                                      (@Tropic.Step.cmp_link q12 q13 q14 q45 q52 (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.ofUnit q12 _ q67 _ (@Tropic.Mag.ofMul q12 _ q16 _ q177 q19 _
                                      (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) q57 _ (@Tropic.spot_intro q12 _ 11 q57 27 (@Eq.refl (Hy ℝ) q57) rfl) (@Eq.refl (Hy ℝ) q57) (@Tropic.Step.cmp_link q12 q13 q14 q57 q165
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ q187 _ _ (@Tropic.spot_intro q12 _ 11 q57 27 (@Eq.refl (Hy ℝ) q57) rfl) q165
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Mag.leftMark _ _ _ _ q186) :); have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 _ q67 q13 q17 _ (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl
                                      (Hy ℝ) q17) rfl) q55 _ q87 (Classical.byContradiction q82) q85 (@Tropic.Mag.leftMark q12 q67 q13 q24 (@Tropic.Mag.leftMark q12 q67 q66 _ (Tropic.Mag.rootMark q12 q67)))) _
                                      (Tropic.Mag.plus _ _ _ _ q189 _ q190) :); have q192 := (Tropic.Mag.plus _ _ _ _ q184 _ (Tropic.Mag.plus _ _ _ _ q185 _ q191) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q120))) q168 _ q192
                                      (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q91) q193 :); (Tropic.Mag.finish _ _ q194 :) :);
                                      have q200 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q164 q195) q199 :); have q260 := (fun (q217 : Tropic.Cmp q12 q13 q14 q59) => have q253 := (fun
                                      (q251 : Tropic.Good q12 false false q5) => Tropic.Step.cmp_link _ _ _ _ q217 (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_right q12 q17 q5 q59 rfl q251) :);
                                      have q254 := (Tropic.Mag.weak _ _ _ _ _ _ q138 _ _ q65 (@And.right _ _ (@cost q2)) q253 q248 :); have q255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 _ q66 q24 q25 _ q65 q14 _ q187 q26 q31
                                      (@Tropic.Mag.rightMark q12 q66 q13 q24 (Tropic.Mag.rootMark q12 q66))) _ q254 :); have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q66 _ (@Tropic.Mag.negUnit q12 _ _
                                      (@Tropic.Mag.ofOne q12 _ _ q65))) _ q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q66 _ (@Tropic.Mag.ofMul q12 _ q17 _ (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl
                                      (Hy ℝ) q17) rfl) q5 _ q138 q59 _ (@Tropic.spot_intro q12 _ 18 q59 27 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q13 q14 q59 q217 (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.plus q12 _ q66 _
                                      (@Tropic.Mag.weak q12 _ q66 q13 q17 _ (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl (Hy ℝ) q17) rfl) q55 _ q87 (Classical.byContradiction q82) q85 q242) _ (@Tropic.Mag.weak q12 _ q66 q13 q14 _ q187 q59 _
                                      (@Tropic.spot_intro q12 _ 18 q59 27 rfl rfl) q217 (Tropic.Step.cmp_link _ _ _ _ q26 q31) q242)) :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _ q65 q75 q86 _
                                      (Tropic.Mag.plus _ _ _ _ q256 _ q257) (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q250 q258) :) :); have q289 := (fun
                                      (q148 : ¬Tropic.Cmp q12 q13 q14 q63) => have q271 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q216 q148) (Tropic.X.D.small _ false _ false _ _ q265 q260) q270 :);
                                      have q288 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q200 q271 q276) q287 :); (Tropic.Step.cmp_link _ _ _ _ q26 q31 q288 :) :); have q291 := (fun
                                      (q147 : Tropic.Good q12 false false q62) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289) (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_right q12 q15 q62 q63 rfl q147) :);
                                      have q295 := (fun (q293 : Tropic.Good q12 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289) (Tropic.Step.cmp_link _ _ _ _ q26 q31)
                                      (Tropic.Step.prod_left q12 q15 q62 q63 rfl q293) :); have q297 := (Tropic.Mag.weak q12
                                      ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55)) (Tropic.fork q12 3 (fun h =>
                                           q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56)
                                           (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15
                                      (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62))
                                      (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) q67 (Scale.v G) q15 (Tropic.Pack.spot (Nat.pow 27 21)) q296 q25 (Tropic.Pack.spot (Nat.pow 27 0)) q65
                                      (Tropic.X.G.upper _ _ _ (XRTrop.val G q8) rfl) q295 q68 :); have q298 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q67 _ (@Tropic.Mag.ofMul q12 _ q15 _ q296 q62 _
                                      (@Tropic.spot_intro q12 _ 20 q62 27 rfl rfl) q63 _ (@Tropic.spot_intro q12 _ 22 q63 27 (@Eq.refl (Hy ℝ) q63) rfl) (@Eq.refl (Hy ℝ) q63) (@Tropic.Step.cmp_link q12 q13 q14 q63
                                      (Classical.byContradiction q289) (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.weak q12 _ q67 q13 q14 _ q187 q63 _ (@Tropic.spot_intro q12 _ 22 q63 27 (@Eq.refl (Hy ℝ) q63) rfl)
                                      (Classical.byContradiction q289) (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Mag.leftMark _ _ _ _ q186)) :); have q299 := (Tropic.Mag.plus _ _ _ _ q292 _ (Tropic.Mag.plus _ _ _ _ q297 _ q298) :);
                                      have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 20 q62 27 rfl rfl) _ _ q65 q146 q291 _ q299 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :);
                                      have q301 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q91) q300 :); (Tropic.Mag.finish _ _ q301 :) :); have q314 := (Tropic.X.G.lower _ _ q14 (XRTrop.val G (q4 - q9))
                                      (@Eq.refl Bool true) (Tropic.Step.cmp_link _ _ _ _ q26 q31) :); have q315 := (Tropic.Mag.weak q12
                                      ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55)) (Tropic.fork q12 3 (fun h =>
                                           q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56)
                                           (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15
                                      (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62))
                                      (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) q139 (Scale.v G) q25 (Tropic.Pack.spot (Nat.pow 27 0)) q65 q14 (Tropic.Pack.spot
                                      (Nat.pow 27 4)) q187 q314 q31 q310 :); have q319 := (fun (q303 : Tropic.Cmp q12 q13 q14 q57) => have q306 := (fun (q304 : Tropic.Good q12 false false q19) => Tropic.Step.cmp_link _ _ _ _ q303
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_right q12 q16 q19 q57 rfl q304) :); have q309 := (fun (q307 : Tropic.Good q12 false false q16) => Tropic.Step.cmp_link _ _ _ _ q303
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_left q12 q16 q19 q57 rfl q307) :); have q311 := (Tropic.Mag.weak q12
                                      ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55)) (Tropic.fork q12 3 (fun h =>
                                           q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56)
                                           (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15
                                      (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62))
                                      (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) q139 (Scale.v G) q16 (Tropic.Pack.spot (Nat.pow 27 8)) q177 q25 (Tropic.Pack.spot (Nat.pow 27 0)) q65
                                      (Tropic.X.G.upper _ _ _ (XRTrop.val G q3) rfl) q309 q310 :); have q312 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q139 _ (@Tropic.Mag.negUnit q12 _ _
                                      (@Tropic.Mag.ofOne q12 _ _ q65))) _ q311 :); have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q139 _ (@Tropic.Mag.ofMul q12 _ q16 _ q177 q19 _
                                      (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) q57 _ (@Tropic.spot_intro q12 _ 11 q57 27 (@Eq.refl (Hy ℝ) q57) rfl) (@Eq.refl (Hy ℝ) q57) (@Tropic.Step.cmp_link q12 q13 q14 q57 q303
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.weak q12 _ q139 q13 q14 _ q187 q57 _ (@Tropic.spot_intro q12 _ 11 q57 27 (@Eq.refl (Hy ℝ) q57) rfl) q303
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31) q140) :); have q316 := (Tropic.Mag.plus _ _ _ _ q312 _ (Tropic.Mag.plus _ _ _ _ q315 _ q313) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q120))) q306 _ q316
                                      (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q317) :) :); have q320 := (Tropic.X.D.negate _ _ _ _ _
                                      (Tropic.X.D.small _ false _ true _ _ q164 q319) q199 :); have q326 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q51 q302) q320 q325 :); have q347 := (fun
                                      (q334 : Tropic.Cmp q12 q13 q14 q63) => have q337 := (fun (q335 : Tropic.Good q12 false false q62) => Tropic.Step.cmp_link _ _ _ _ q334 (Tropic.Step.cmp_link _ _ _ _ q26 q31)
                                      (Tropic.Step.prod_right q12 q15 q62 q63 rfl q335) :); have q340 := (fun (q338 : Tropic.Good q12 false false q15) => Tropic.Step.cmp_link _ _ _ _ q334 (Tropic.Step.cmp_link _ _ _ _ q26 q31)
                                      (Tropic.Step.prod_left q12 q15 q62 q63 rfl q338) :); have q341 := (Tropic.Mag.weak q12
                                      ({ base := 27, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q25) (Tropic.fork q12 1 (fun h => Q 510000000) fun h => q55)) (Tropic.fork q12 3 (fun h =>
                                           q19) (Tropic.fork q12 4 (fun h => q14) fun h => q17))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q20) (Tropic.fork q12 7 (fun h => q18) fun h => q16)) (Tropic.fork q12 9 (fun h => q56)
                                           (Tropic.fork q12 10 (fun h => q45) fun h => q57)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q58) (Tropic.fork q12 13 (fun h => q23) fun h => q5)) (Tropic.fork q12 15
                                      (fun h => q28) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q24) fun h => q24))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q59) (Tropic.fork q12 19 (fun h => q60) fun h => q62))
                                      (Tropic.fork q12 21 (fun h => q15) (Tropic.fork q12 22 (fun h => q63) fun h => q6)))) }) q139 (Scale.v G) q15 (Tropic.Pack.spot (Nat.pow 27 21)) q296 q25 (Tropic.Pack.spot (Nat.pow 27 0)) q65
                                      (Tropic.X.G.upper _ _ _ (XRTrop.val G q8) rfl) q340 q310 :); have q342 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q139 _ (@Tropic.Mag.negUnit q12 _ _
                                      (@Tropic.Mag.ofOne q12 _ _ q65))) _ q341 :); have q343 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q139 _ (@Tropic.Mag.ofMul q12 _ q15 _ q296 q62 _
                                      (@Tropic.spot_intro q12 _ 20 q62 27 rfl rfl) q63 _ (@Tropic.spot_intro q12 _ 22 q63 27 (@Eq.refl (Hy ℝ) q63) rfl) (@Eq.refl (Hy ℝ) q63) (@Tropic.Step.cmp_link q12 q13 q14 q63 q334
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.weak q12 _ q139 q13 q14 _ q187 q63 _ (@Tropic.spot_intro q12 _ 22 q63 27 (@Eq.refl (Hy ℝ) q63) rfl) q334
                                      (Tropic.Step.cmp_link _ _ _ _ q26 q31) q140) :); have q344 := (Tropic.Mag.plus _ _ _ _ q342 _ (Tropic.Mag.plus _ _ _ _ q315 _ q343) :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (@Tropic.spot_intro q12 _ 20 q62 27 rfl rfl) _ _ q65 q146 q337 _ q344 (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q345) :) :);
                                      have q361 := (fun (q10 : ¬Tropic.Cmp q12 q13 q14 q20) => have q354 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q333 q10)
                                      (Tropic.X.D.small _ false _ false _ _ q216 q347) q353 :); have q360 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q326 q354 q359) q287 :); (Tropic.Step.cmp_link _ _ _ _ q26 q31 q360 :) :);
                                      have q367 := (fun (q363 : ¬Tropic.Cmp q12 q13 q17 q55) => have q364 := (Tropic.X.D.small q12 false q17 false q55 q48 q78 q363 :); have q365 := (Tropic.Step.prod_left q12 q17 q19 q20 rfl
                                      (Tropic.X.D.donePos _ _ _ _ q364 q50) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q361) (Tropic.Step.cmp_link _ _ _ _ q26 q31) q365 :) :); have q370 := (fun
                                      (q368 : Tropic.Good q12 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q361) (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Step.prod_left q12 q17 q19 q20 rfl q368) :);
                                      have q371 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q367) q370 :); have q372 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _ q65 q75 q371 _
                                      (@Tropic.Mag.weak q12 _ q67 _ q25 _ q65 q55 _ q87 (@Tropic.X.G.lower q12 _ q55 (XRTrop.val G (q8 + q3 - 0)) (@Eq.refl Bool true) q371) q31 q68) q90 :); have q373 := (Tropic.Mag.plus _ _ _ _
                                      (@Tropic.Mag.ofUnit q12 _ q67 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q65))) _ (@Tropic.Mag.plus q12 _ q67 _ (@Tropic.Mag.weak q12 _ q67 q24 q25 _ q65 q14 _ q187 q26 q31
                                      (@Tropic.Mag.rightMark q12 q67 q13 q24 q186)) _ (@Tropic.Mag.strong q12 _ q67 q24 q55 _ q87 q25 _ q65 q75 q371)) :); have q374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q67 _
                                      (@Tropic.Mag.ofMul q12 _ q17 _ (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl (Hy ℝ) q17) rfl) q19 _ (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) q20 _ (@Tropic.spot_intro q12 _ 6 q20 27 rfl rfl) rfl
                                      (@Tropic.Step.cmp_link q12 q13 q14 q20 (Classical.byContradiction q361) (Tropic.Step.cmp_link _ _ _ _ q26 q31)))) _ (@Tropic.Mag.plus q12 _ q67 _ (@Tropic.Mag.weak q12 _ q67 q13 q17 _
                                      (@Tropic.spot_intro q12 _ 5 q17 27 (@Eq.refl (Hy ℝ) q17) rfl) q55 _ q87 (Classical.byContradiction q367) q370 (Tropic.Mag.leftMark _ _ _ _ q186)) _ (@Tropic.Mag.weak q12 _ q67 q13 q14 _ q187 q20 _
                                      (@Tropic.spot_intro q12 _ 6 q20 27 rfl rfl) (Classical.byContradiction q361) (Tropic.Step.cmp_link _ _ _ _ q26 q31) (Tropic.Mag.leftMark _ _ _ _ q186))) :); have q377 := (fun
                                      (q362 : ¬Tropic.Good q12 false false q19) => have q375 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 3 q19 27 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                      (@Scale.res_approx G q5) (Classical.byContradiction q120))) q362 _ (Tropic.Mag.plus _ _ _ _ q373 _ q374) (@Tropic.checked q12 _ _ 27 rfl (@Eq.refl Bool true)) :);
                                      have q376 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q372) q375 :); (Tropic.Mag.finish _ _ q376 :) :); have q378 := (Tropic.Step.prod_right q12 q17 q19 q20 rfl
                                      (Classical.byContradiction q377) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q361) (Tropic.Step.cmp_link _ _ _ _ q26 q31) q378 :)
                                    exact Classical.byContradiction q380)

theorem Plays.line_eq (p : d.Plays) (ov : Valid v) (ow : Valid w)
    (e : ∀ i, sign s * (g.val * v i) = sign t * (h.val * w i)) :
    d.line g v s N ≈ᵣ[peak G] d.line h w t N := by
  refine Bay.Cal.ext (d.line_beam ..).fst (d.line_beam ..).fst ?_
  intro Z z
  have card := smallCard (G:=G)
  have k : Scale.sum (fun i => (d.cell g v s i).pair Z) =ₐ[peak G]
      Scale.sum (fun i => (d.cell h w t i).pair Z) := by
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), AlmostEq (peak G) (Ray.pair (cell d g v s i) Z) (Ray.pair (cell d h w t i) Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cell _ qi1 κ C E d q1) (@legal_auto _ _ _ Gain.instAllLegal g q1) :); have q5 := (Plot.app q4 (@legal_auto _ _ _
          (instAllLegalEl Weights) v q1) :); have q6 := (Plot.app q5 (@legal_auto _ _ _ (instAllLegalEl Bit) s q1) :); have q7 := (Plot.app (@Ray.legal_pair G κ C E q1) (Plot.app q6 q3) :); have q8 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) Z q1 :); (Plot.app q7 q8 :)
        have q10 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (cell d g v s i) Z) q9
        have q11 := @instSmallBankOfDeep _ qi1
        have q12 := @Scale.small_hFinite _ _ q11
        have q13 := @testable_sub _ (HFinset.pred (HFinset.univ Bank)) (@Scale.Small.testable _ _ q11)
        have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
        have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
        have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank))) (fun i => Ray.pair (cell d g v s i) Z) q10
        have q25 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El Bank) (q19 : Plot q18) => have q20 := (Plot.app (@legal_cell _ qi1 κ C E d q17) (@legal_auto _ _ _ Gain.instAllLegal h q17) :); have q21 := (Plot.app q20
          (@legal_auto _ _ _ (instAllLegalEl Weights) w q17) :); have q22 := (Plot.app q21 (@legal_auto _ _ _ (instAllLegalEl Bit) t q17) :); have q23 := (Plot.app (@Ray.legal_pair G κ C E q17) (Plot.app q22 q19) :);
          have q24 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q17 :); (Plot.app q23 q24 :)
        have q26 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (cell d h w t i) Z) q25
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank))) (fun i => Ray.pair (cell d h w t i) Z) q26
        have q28 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount Bank (HFinset.univ Bank))
        have q29 := @Scale.instIsStrictOrderedRingR G
        have q30 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q12 q15
        have q31 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q12 (@Scale.Small.testable _ _ q11) q15
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false (peak G)) _ _ _ _ q16 q27 card q0)); intro i
    have m := cell_pair g s i ov z
    rw [e i] at m
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Ray.pair (cell d g v s i) Z
     let q3 := Ray.pair (cell d h w t i) Z
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := q2 - q3
     let q9 := Scale.res G (sign t * (h.val * hintCast (ieval w i))) * Ray.pair (X d (ipair live i) plus) Z
     have q10 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 5 (q2 - q9) 13 rfl rfl
     have q11 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 6 q9 13 rfl rfl
     have q12 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 4 q2 13 rfl rfl
     have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q6 q2 q9)
     have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 13 rfl rfl) q9 _ q11 q3 _ (@Tropic.spot_intro q6 _ 3 q3 13 rfl rfl) (@Tropic.Op.subRow q6 q3 q9))
     have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 3 q3 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 4 q2 13 rfl rfl)
       (@Tropic.Op.subRow q6 q2 q3))) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
     have q20 := Tropic.Mag.rootMark q6 (Scale.res G (Scale.v polish))
     have q21 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 1 (Tropic.Step.one q6) 13 rfl rfl
     have q22 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 2 q8 13 rfl rfl
     have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) (q3 - q9)) (@Iff.refl _) (@cell_pair _ qi1 _ _ _ _ _ _ h t i ow z)
     have q28 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) 0 (q3 - q9) 13 rfl rfl
     have q30 := Tropic.Lin.ofZero _ _ false q8 _ q15
     have q35 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2)
       (Tropic.fork q6 5 (fun h => q2 - q9) fun h => q9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     have q37 := fun (q1 : ¬AlmostEq (peak G) q2 q3) => have q18 := (fun (q17 : ¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q18) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@cell_pair G qi1 κ C E d w Z h t i ow z))) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q22 (Classical.byContradiction q18)
       (Tropic.Step.cmp_z _ _ _ _ q23) q20 :); have q27 := (fun (q16 : Tropic.Cmp q6 q7 q8 (q2 - q9)) => have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q22 _ _ q10 q16 q19 (@Tropic.Mag.twoMark q6 _)) :);
       have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q6 _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ q25 (@Tropic.checked q6 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ q26 :) :); have q32 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (q3 - q9)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q27)
       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q4) :); (Tropic.Lin.finish q6
       ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3 - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h =>
       q2 - q9) fun h => q9)) }) false q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q29) 0 (@Tropic.checked q6 _ _ 13 rfl rfl) q19 :) :);
       have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q19 :); have q34 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q22 _ _ q28 (Classical.byContradiction q32) q19
       (@Tropic.Mag.twoMark q6 _)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q21 q23 q33 _ q34 q35 :); (Tropic.Mag.finish _ _ q36 :)
     exact Classical.byContradiction q37)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.pair (Deck.line d g v s N) Z
   let q3 := Ray.pair (Deck.line d h w t N) Z
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   have q9 := @instSmallBankOfDeep _ qi1
   have q10 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 2 q8 17 rfl rfl
   have q11 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 3 q3 17 rfl rfl
   have q12 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 4 q2 17 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q6 q2 q3)
   have q14 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 5 ((Scale.sum fun i => Ray.pair
     (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) 17 rfl rfl
   have q15 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 6 (Scale.sum fun i => Ray.pair
     (cell d h w t i) Z) 17 rfl rfl
   have q16 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 7 (Scale.sum fun i => Ray.pair
     (cell d g v s i) Z) 17 rfl rfl
   have q17 := Tropic.Op.subRow q6 (Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Scale.sum fun i => Ray.pair (cell d h w t i) Z)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 17 rfl rfl) _ _ q16 q2 _ q12 (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 0 _ 17 rfl rfl) _ _ q15 q3 _ q11 (@Tropic.Op.subRow q6 q3 _)))
   have q20 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q24 := @Bay.Score.eq _ _ _ _ _ _ _ q9 _ _ (@sheet _ qi1 _ _ _ _ p h w t) _ z
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) (q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z)) (@Iff.refl _) q24
   have q31 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 8 (q2 - Scale.sum fun i =>
     Ray.pair (cell d g v s i) Z) 17 rfl rfl
   have q32 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 1
     (Tropic.Step.one q6) 17 rfl rfl
   have q33 := @Bay.Score.eq _ _ _ _ _ _ _ q9 _ _ (@sheet _ qi1 _ _ _ _ p g v s) _ z
   have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z)) (@Iff.refl _) q33
   have q36 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                      fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q39 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) 0 (q3 - Scale.sum fun i =>
     Ray.pair (cell d h w t i) Z) 17 rfl rfl
   have q45 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8)
                                      fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6
     (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q47 := fun (q1 : ¬AlmostEq (peak G) q2 q3) => have q23 := (fun (q22 : ¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (fun (q21 : Tropic.Cmp q6 q7 q8 ((Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z)) =>
     have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) k) (Tropic.Step.cmp_link _ _ _ _ q21 q26) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ _ _
     (@Tropic.spot_intro q6 _ 1 _ 17 rfl rfl) q8 _ q10 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q10 _ _ q14 q21 q26 (@Tropic.Mag.twoMark q6 _)))
     (@Tropic.checked q6 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q28) :);
     have q38 := (fun (q30 : Tropic.Cmp q6 q7 q8 (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z)) => have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ _ _ q32 q8 _ q10 (Classical.byContradiction q23)
     (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q10 _ _ q31 q30 q26 (@Tropic.Mag.twoMark q6 _)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q34
     (Tropic.Step.cmp_link _ _ _ _ q30 q26) _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q42 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z)) => have q40 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q31 q38) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q4) :); (Tropic.Lin.finish q6
     ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => q3 - Scale.sum fun i => Ray.pair (cell d h w t i) Z) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q3)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q2) fun h_1 => (Scale.sum fun i => Ray.pair (cell d g v s i) Z) - Scale.sum fun i => Ray.pair (cell d h w t i) Z) (Tropic.fork q6 6 (fun h_1 => Scale.sum fun i => Ray.pair (cell d h w t i) Z)
     (Tropic.fork q6 7 (fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z) fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z))) }) false q8 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q8 17 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0))))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q40) 0 (@Tropic.checked q6 _ _ 17 rfl rfl) q26 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q26 :); have q44 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 _ _ _ _ _ q32 q8 _ q10 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q10 _ _ q39 (Classical.byContradiction q42) q26
     (@Tropic.Mag.twoMark q6 _)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q32 q25 q43 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem Plays.line_zero (p : d.Plays) (g s) (e : ∀ i, v i = 0) :
    d.line g v s N ≈ᵣ[peak G] 0 := by
  refine Bay.Cal.ext (d.line_beam ..).fst .zero ?_
  intro Z z
  have k : Scale.sum (fun i => (d.cell g v s i).pair Z) = 0 := by
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), Ray.pair (cell d g v s i) Z = 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cell _ qi1 κ C E d q1) (@legal_auto _ _ _ Gain.instAllLegal g q1) :); have q5 := (Plot.app q4 (@legal_auto _ _ _
          (instAllLegalEl Weights) v q1) :); have q6 := (Plot.app q5 (@legal_auto _ _ _ (instAllLegalEl Bit) s q1) :); have q7 := (Plot.app (@Ray.legal_pair G κ C E q1) (Plot.app q6 q3) :); have q8 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) Z q1 :); (Plot.app q7 q8 :)
        have q10 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (cell d g v s i) Z) q9
        have q11 := @instSmallBankOfDeep _ qi1
        have q12 := @Scale.small_hFinite _ _ q11
        have q13 := @testable_sub _ (HFinset.pred (HFinset.univ Bank)) (@Scale.Small.testable _ _ q11)
        have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
        have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
        have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank))) (fun i => Ray.pair (cell d g v s i) Z) q10
        have q17 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank)))
        have q18 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount Bank (HFinset.univ Bank))
        have q19 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q16 q17 True.intro q0)); intro i; rw [d.cell_zero _ _ _ (e i),Ray.zero_pair]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.pair (Deck.line d g v s N) Z
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - Ray.pair 0 Z
   have q7 := @instSmallBankOfDeep _ qi1
   have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 2 q6 11 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 3 (Ray.pair 0 Z) 11 rfl rfl
   have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 4 q2 11 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q5 q2 (Ray.pair 0 Z))
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q2 _ q10 (@Tropic.Op.subRow q5 q2 _))
   have q13 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q14 := Tropic.Lin.ofGood _ _ false q6 true _ _ q9 (@Ray.zero_pair G κ C E Z)
   have q15 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14
   have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 5 (Scale.sum fun i => Ray.pair (cell d g v s i) Z) 11 rfl rfl
   have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 0 (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) 11 rfl rfl
   have q18 := Tropic.Lin.ofGood q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) false q6 false (Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.Pack.spot (Nat.pow 11 5)) q16 k
   have q23 := @Bay.Score.eq _ _ _ _ _ _ _ q7 _ _ (@sheet _ qi1 _ _ _ _ p g v s) _ z
   have q24 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.res G (Scale.v polish)) (Tropic.Step.one q5) (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z)) (@Iff.refl _) q23
   have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) 1 (Tropic.Step.one q5) 11 rfl rfl
   have q31 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2)))))) 11 rfl rfl
   have q33 := fun (q1 : ¬AlmostEq (peak G) q2 (Ray.pair 0 Z)) => have q22 := (fun (q21 : ¬Tropic.Cmp q5 (Scale.res G (Scale.v polish)) (Tropic.Step.one q5) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z)) =>
     have q19 := (Tropic.Lin.ofSmall q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3
     (fun h => Ray.pair 0 Z) (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) false q6 false (q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.Pack.spot (Nat.pow 11 0)) q17 q3 :);
     have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q18 (Tropic.Pack.spot (Nat.pow 11 0)) q19 :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - Scale.sum fun i => Ray.pair (cell d g v s i) Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (Tropic.fork q5 3 (fun h => Ray.pair 0 Z)
     (Tropic.fork q5 4 (fun h => q2) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) Z)) }) false q6 false (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q5 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q25 :);
     have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q29 q6 _ q8 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ _ q6 _ q8 _ _ q17
     (Classical.byContradiction q27) q25 (@Tropic.Mag.twoMark q5 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q29 q24 q28 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact Classical.byContradiction q33)

theorem Plays.line_add (p : d.Plays) (g : Gain)
    (ou : Valid u) (ov : Valid v) (ow : Valid w) (e : ∀ i, u i = v i + w i) :
    d.line g u plus N ≈ᵣ[peak G] d.line g v plus N + d.line g w plus N := by
  have vc := (d.line_beam g v plus N).fst
  have wc := (d.line_beam g w plus N).span
  refine Bay.Cal.ext (d.line_beam ..).fst (vc.add wc.cal) ?_
  intro Z z
  have card := smallCard (G:=G)
  have k : Scale.sum (fun i => (d.cell g u plus i).pair Z) =ₐ[peak G]
      Scale.sum (fun i => (d.cell g v plus i).pair Z) +
      Scale.sum (fun i => (d.cell g w plus i).pair Z) := by
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), AlmostEq (peak G) (Ray.pair (cell d g u plus i) Z) (Ray.pair (cell d g v plus i) Z + Ray.pair (cell d g w plus i) Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cell _ qi1 κ C E d q1) (@legal_auto _ _ _ Gain.instAllLegal g q1) :); have q5 := (Plot.app q4 (@legal_auto _ _ _
          (instAllLegalEl Weights) u q1) :); have q6 := (Plot.app q5 (@legal_auto _ _ _ (instAllLegalEl Bit) plus q1) :); have q7 := (Plot.app (@Ray.legal_pair G κ C E q1) (Plot.app q6 q3) :); have q8 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) Z q1 :); (Plot.app q7 q8 :)
        let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q11 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (cell d g u plus i) Z) q9
        have q12 := @instSmallBankOfDeep _ qi1
        have q13 := @Scale.small_hFinite _ _ q12
        let q14 := HMeasure.count (HFinset.univ Bank)
        have q15 := @testable_sub _ (HFinset.pred (HFinset.univ Bank)) (@Scale.Small.testable _ _ q12)
        have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
        have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval q14) (fun i => Ray.pair (cell d g u plus i) Z) q11
        have q27 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El Bank) (q21 : Plot q20) => have q22 := (Plot.app (@legal_cell _ qi1 κ C E d q19) (@legal_auto _ _ _ Gain.instAllLegal g q19) :); have q23 := (Plot.app q22
          (@legal_auto _ _ _ (instAllLegalEl Weights) v q19) :); have q24 := (Plot.app q23 (@legal_auto _ _ _ (instAllLegalEl Bit) plus q19) :); have q25 := (Plot.app (@Ray.legal_pair G κ C E q19) (Plot.app q24 q21) :);
          have q26 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q19 :); (Plot.app q25 q26 :)
        have q28 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (cell d g v plus i) Z) q27
        have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval q14) (fun i => Ray.pair (cell d g v plus i) Z) q28
        have q38 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El Bank) (q32 : Plot q31) => have q33 := (Plot.app (@legal_cell _ qi1 κ C E d q30) (@legal_auto _ _ _ Gain.instAllLegal g q30) :); have q34 := (Plot.app q33
          (@legal_auto _ _ _ (instAllLegalEl Weights) w q30) :); have q35 := (Plot.app q34 (@legal_auto _ _ _ (instAllLegalEl Bit) plus q30) :); have q36 := (Plot.app (@Ray.legal_pair G κ C E q30) (Plot.app q35 q32) :);
          have q37 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q30 :); (Plot.app q36 q37 :)
        have q39 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (cell d g w plus i) Z) q38
        have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval q14) (fun i => Ray.pair (cell d g w plus i) Z) q39
        have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount Bank (HFinset.univ Bank))
        have q42 := @Scale.instIsStrictOrderedRingR G
        have q43 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q13 q17
        have q44 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q13 (@Scale.Small.testable _ _ q12) q17
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false (peak G)) _ _ _ _ q18 (Sums.add _ q29 q40) card q0)); intro i
    have a := cell_pair g plus i ou z
    have c : G.res (sign plus * (g.val * u i)) =
        G.res (sign plus * (g.val * v i)) + G.res (sign plus * (g.val * w i)) := by
      rw [e i,hintCast_add,mul_add,mul_add,sign_plus]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := g.val * hintCast (ieval v i)
       let q3 := 1 * q2
       let q4 := g.val * hintCast (ieval w i)
       let q5 := 1 * q4
       let q6 := q3 + q5
       let q7 := Scale.res G q6
       let q8 : (Hy ℝ) := hintCast (ieval v i)
       let q9 := 1 * (g.val * q8)
       let q10 := Scale.res G q9
       let q11 : (Hy ℝ) := hintCast (ieval w i)
       let q12 := 1 * (g.val * q11)
       let q13 := Scale.res G q12
       let q14 := q10 + q13
       have q15 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 509000000 rfl
       have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
       let q18 := Q 503600000
       let q19 := Tropic.Step.one q17
       have q20 := @Iff.mp _ (¬Tropic.Cmp q17 q18 (Q 509000000) q19) (@Iff.refl _) (Q_gap q15)
       have q21 := Tropic.Step.cmp_link q17 (Scale.v (QS 509000000)) (Q 509000000) q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
       have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
       have q23 := @Iff.mp _ (¬Tropic.Cmp q17 (Q 509000000) (Q 510000000) q19) (@Iff.refl _) (Q_gap q22)
       let q24 := Scale.R.val q13
       let q25 := q12 - q24
       let q26 := Scale.R.val q7
       let q27 := Scale.R.val q10
       let q28 := Tropic.Op.sub q17 q26 (q27 + q24)
       let q29 := Tropic.Step.cost q17 (Scale.v (QS 509000000))
       let q30 : (Hy ℝ) := hintCast (hnatCast cap)
       let q31 := Tropic.Op.sub q17 (hintCast |ieval w i|) q30
       let q32 : (Hy ℝ) := hnatCast (QN 503600000)
       let q33 := Tropic.Op.mul q17 q32 g.val
       let q34 := q6 - q26
       let q35 := q9 - q27
       let q36 := Tropic.Op.sub q17 (hintCast |ieval v i|) q30
       have q37 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) 1
         (Q 510000000) 17 rfl rfl
       have q38 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 0 q19 17 rfl rfl
       let q39 := Tropic.Step.two q17
       have q40 := Tropic.Mag.rootMark q17 (Tropic.Mag.join q17 q39 (Scale.v G))
       have q41 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q38 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rightMark _ _ _ _ q40)
       have q42 := @Iff.mp _ (¬Tropic.Cmp q17 q39 (Q 510000000) q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q43 := Tropic.checked q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                           q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                           (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 1))))) 17 rfl rfl
       have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q37 q42 q21 _ q41 q43
       let q46 := Tropic.Mag.join q17 q39 q18
       let q47 := Tropic.Mag.join q17 (Tropic.Mag.join q17 q46 (Q 509000000)) (Scale.v G)
       have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q17 q47)
       have q49 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q38 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q23) q48
       have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q37 q42 q21 _ q49 q43
       have q51 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q17 q47 _ _ (Tropic.Mag.rootMark q17 q47))
       have q52 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) 6
         (Q 509000000) 17 rfl rfl
       have q53 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) 7
         (Tropic.Step.cost q17 (Q 509000000)) 17 rfl rfl
       have q54 := Tropic.Mag.weak _ _ _ q39 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q17 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.leftMark _ _ _ _ q51)
       have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q17 _ q47 _ _ (@Tropic.spot_intro q17 _ 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q17 q47 q46 _ (@Tropic.Mag.leftMark q17 q47 _ _ (Tropic.Mag.rootMark q17 q47)))) _ q54
       have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 _ q47 _ (@Tropic.Mag.ofOne q17 _ _ q38)) _ q55
       have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 6 _ 17 rfl rfl) q20 q21 _ q56 (@Tropic.checked q17 _ _ 17 rfl rfl)
       have q58 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q57) (@Tropic.Mag.forceOut q17 _ q47 _ q19 _ q38 _ _ q37 q23 q21 _ q49 q43)
       let q60 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) g.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
       let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q60
       let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) q60)
       have q63 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q17) q60
       have q64 := @Cash.Proof.preR _ (Tropic.X.NF.setup q17) q11 _ _ _ 1 q63
       have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
       have q66 := Tropic.X.NF.mul q17 g.val q11 q4 q61 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) q62
         (@Eq.refl (Hy ℝ) q4) (Tropic.X.NF.atom q17 g.val) (Tropic.X.NF.atom q17 q11) q65
       have q68 := Tropic.Op.scaleMul _ q19 q4 q5 _ _ rfl (Tropic.Op.oneRow q17)
       have q69 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) q60)
       have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 (@Eq.refl Bool true)
       have q71 := Tropic.X.NF.scale q17 q4 q5 q62 q62 0 1 0 0 (@Eq.refl Bool true) q68 q66 q70
       have q75 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 9 g.val 17 rfl rfl
       have q76 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 17 q11 17 rfl rfl
       have q77 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 14 q4 17 rfl rfl
       have q85 := fun (q83 : Tropic.Good q17 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q17 true true q18) (Tropic.Op.ltNot q17 (Tropic.Step.zero q17) q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q17 q18 true q83)
       have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q17 q46)
       have q87 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 11 q18 17 rfl rfl
       have q88 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                              q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                              (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) 10
         (Tropic.Step.cost q17 q18) 17 rfl rfl
       have q89 := Tropic.Mag.weak _ _ _ q39 _ _ q87 _ _ q88 (Tropic.Step.cost_lb q17 q18) q85 q86
       have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q17 _ q46 q18 _ (@Tropic.spot_intro q17 _ 10 _ 17 rfl rfl) (@Tropic.Mag.rightMark q17 q46 q39 q18 (@Tropic.Mag.rootMark q17 q46))) _ q89
       have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 _ q46 _ (@Tropic.Mag.ofOne q17 _ _ q38)) _ q90
       have q92 := @Iff.mp _ (¬Tropic.Cmp q17 q39 q18 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q93 := Tropic.checked q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                           q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                           (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))))) 17 rfl rfl
       have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q87 q92 q21 _ q91 q93
       have q97 := fun (q95 : Tropic.Good q17 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q95)
       have q104 := fun (q82 : Tropic.Cmp q17 q39 q29 q19) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 4 q29 17 rfl rfl) _ _ q38 q82 q97 q86 :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _
         (@Tropic.Mag.strong q17 _ q46 q39 q19 _ q38 q18 _ q87 q92 q21) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q17 _ 4 q29 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q99 _ q90) (@Tropic.checked q17 _ _ 17 rfl
         (@Eq.refl Bool true)) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ q38 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20) q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q52 q20 q21 _ q101
         (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q102) :)
       have q105 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                               q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                               (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 4 q29 17 rfl rfl
       have q106 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                               q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                               (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) 5
         (Scale.v (QS 509000000)) 17 rfl rfl
       have q107 := Tropic.Mag.weak _ _ _ q39 _ _ q105 _ _ q106 (Tropic.Step.cost_ub _ _ q104) q97 (Tropic.Mag.leftMark _ _ _ _ q51)
       have q108 := Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q17 _ q47 _ _ _ q106 q19 _ q38 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q17 q39 q29 _ (Tropic.Step.cost_ub _ _ q104) q97) (@Tropic.Mag.rightMark q17 q47 q46 _
         (@Tropic.Mag.leftMark q17 q47 _ _ (Tropic.Mag.rootMark q17 q47))))
       have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 _ q47 _ (@Tropic.Mag.negUnit q17 _ _ (@Tropic.Mag.ofOne q17 _ _ q38))) _ q108
       have q110 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q17 _ 4 q29 17 rfl rfl) _ q109 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true))
       have q116 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) q60
       have q117 := @Cash.Proof.preL _ (Tropic.X.NF.setup q17) (|q11|) _ _ _ 1 q116
       have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
       have q119 := @Cash.Proof.preL _ (Tropic.X.NF.setup q17) q11 _ _ _ 1 q116
       have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
       have q121 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) q60)) q62
       have q122 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q118 q120 q121
       let q123 := Tropic.Op.neg q17 q11
       have q124 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q17 (Tropic.Op.sub q17 |q11| q123) g.val)
       have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q126 := Tropic.X.NF.sub _ (Tropic.Step.zero q17) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ _ (Tropic.Op.negRow q17 q11) rfl (Tropic.X.NF.atom q17 q11) q125
       have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q128 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q129 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q127 q128
       have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (|q11|) q123) (Tropic.X.NF.atom q17 (|q11|)) q126 q129
       have q131 := Tropic.X.NF.mul _ _ _ _ _ _ _ q124 q130 (Tropic.X.NF.atom q17 g.val) q122
       have q133 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17))
       have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) q60) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) q60) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q134 q135 q133
       have q137 := Tropic.Op.aliasEq q17 (hintCast |ieval w i|) (|q11|) (Cash.NSARules.int_abs (ieval w i))
       have q138 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))
       have q139 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
       have q140 := Tropic.X.NF.scale q17 (|q11|) (hintCast |ieval w i|) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) 0 1 0 0 rfl q137
         (Tropic.X.NF.atom q17 (|q11|)) q139
       have q141 := Tropic.Op.aliasEq q17 q30 q32 (Cash.NSARules.int_nat cap)
       have q142 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))
       have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 (@Eq.refl Bool true)
       have q144 := Tropic.X.NF.scale q17 q32 q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) 0 1 0 0 (@Eq.refl Bool true) q141
         (Tropic.X.NF.atom q17 q32) q143
       have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q145 q128
       have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (hintCast |ieval w i|) q30) q140 q144 q146
       have q148 := @Cash.Proof.preL _ (Tropic.X.NF.setup q17) q32 _ _ _ 1 q116
       have q149 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q148 rfl
       have q150 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) q60)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) q60))
       have q151 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q118 q149 q150
       have q152 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q17 q31 g.val)) q147 (Tropic.X.NF.atom q17 g.val) q151
       have q157 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q125 q128
       have q158 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (|q11|) q11) (Tropic.X.NF.atom q17 (|q11|)) (Tropic.X.NF.atom q17 q11) q157
       have q159 := Tropic.X.D.good _ true q31 false _ _ q158 (Tropic.Op.maxX q17 q11 q123)
       have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q138 rfl
       have q161 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))
       have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q161 rfl
       have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q164 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q160 q162 q163
       have q165 := Tropic.X.D.good _ true q31 false _ _ q130 (Tropic.Op.maxY q17 q11 q123)
       have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q161 rfl
       have q167 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q168 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q160 q166 q167
       have q169 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
       have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q169 q170 q128
       have q172 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q159 q164) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q165 q168) q171
       let q173 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
       have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q176 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q174 q175
       have q177 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q32 q18) (Tropic.X.NF.atom q17 q32) (Tropic.X.NF.atom q17 q18) q176
       have q178 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q32 q18) (@QN_cast _))
       have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q179 q174 q133
       have q181 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q31 _ _ _ q177 q178) q180
       have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q184 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q185 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q174 q184
       have q187 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q189 := Tropic.X.Map.weak q17 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|ieval w i|) (hnatCast cap)
       have q190 := @Iff.mp _ (Tropic.Good q17 true true q31) q189 (ow i)
       have q204 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q17 q32 q18) (@QN_cast _))
       have q206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q173)
       have q207 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q145 q206
       have q211 := fun (q203 : ¬Tropic.Cmp q17 q39 q18 q32) => have q205 := (Tropic.X.D.small q17 true q18 true q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) (Tropic.X.NF.atom q17 q32) q203 :); have q208 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q205 q179) (Tropic.X.D.good _ _ q18 _ _ _ q177 q204) q207 :);
         have q209 := (Tropic.X.D.doneNeg _ _ _ _ _ q208 (Tropic.X.NF.atom q17 q18) q174 :); (@Iff.mp (0 < q18) (¬Tropic.Good q17 true true q18) (Tropic.Op.ltNot q17 (Tropic.Step.zero q17) q18) (@And.left _ _ (@Q_large _)) q209 :)
       have q212 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q211) q85
       have q220 := fun (q216 : ¬Tropic.Cmp q17 q39 q32 q18) => have q217 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q17 _ q32 _ _ _ (@Tropic.X.D.negate q17 _ q32 _ _ (@Tropic.X.D.small q17 _ q32 _ q18 _
         (Tropic.X.NF.atom q17 q18) q216) q182) (@Tropic.X.D.negate q17 _ q32 _ _ (@Tropic.X.D.good q17 _ q32 _ _ _ q177 q178) q180) q185) (Tropic.X.NF.atom q17 q32) q145 :); have q218 := (Tropic.Step.sign_zero q17 q32
         (Cash.NSARules.nat_nonneg (QN 503600000)) q217 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q211) q85 q218 :)
       have q221 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 15 q32 17 rfl rfl) _ _ q87 (Classical.byContradiction q220) q212 (Tropic.Mag.leftMark _ _ _ _ q51)
       have q227 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
       have q228 := Tropic.X.NF.mul q17 q32 g.val q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) q61
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) q60)) (@Eq.refl (Hy ℝ) q33) (Tropic.X.NF.atom q17 q32) (Tropic.X.NF.atom q17 g.val) q227
       have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) q60) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q230 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) q60))
       have q231 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q229 q230
       have q233 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) q60) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q234 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) q60))
       have q235 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q233 q234
       have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) q60) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q241 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q242 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q241 q125 q133
       have q250 := Tropic.Step.prod_sign _ _ _ _ rfl _ false q190 (And.left (cost g))
       have q259 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q11|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q260 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q261 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))))
       have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q259 q260 q261
       have q265 := @Iff.mp _ (Tropic.Good q17 false false (Tropic.Op.sub q17 q32 q18)) (Tropic.Op.eqSub q17 q32 q18) (QN_cast 503600000)
       have q266 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q182 q175
       have q268 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q269 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q145 q268
       have q278 := fun (q45 : ¬Tropic.Cmp q17 (Scale.v G) q5 q19) => have q73 := (fun (q59 : ¬Tropic.Cmp q17 q39 q5 q4) => have q67 := (Tropic.X.D.small q17 false q5 false q4 q62 q66 q59 :); (Tropic.Step.cmp_z _ _ _ _ q45
         (Tropic.X.D.donePos _ _ _ _ q67 q71) :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) :); have q78 := (Tropic.Mag.ofMul _ _ _ _ q75 _ _ q76 _ _ q77 (@Eq.refl
         (Hy ℝ) q4) q74 :); have q81 := (fun (q79 : Tropic.Good q17 false false g.val) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.prod_left q17 g.val q11 q4 rfl q79) :);
         have q111 := (Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ q38 (And.right (cost g)) q81 q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.marked q17 _ q47 q18 _ q88 (@Tropic.Mag.rightMark q17 q47 q39 q18 q51)) :);
         have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q78) _ q112 :); have q154 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q17 _ q47 _ (@Tropic.Mag.marked q17 _ q47 q18 _ q88
         (@Tropic.Mag.rightMark q17 q47 q39 q18 q51)) _ (@Tropic.Mag.weak q17 _ q47 q39 q18 _ q87 _ _ q88 (Tropic.Step.cost_lb q17 q18) q85 (Tropic.Mag.leftMark _ _ _ _ q51))) :); have q201 := (fun (q153 : Tropic.Cmp q17 q39 q4
         (Tropic.Op.mul q17 q31 g.val)) => have q155 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 _ q47 _ (@Tropic.Mag.ofMul q17 _ q31 _ (@Tropic.spot_intro q17 _ 12 q31 17 rfl rfl) _ _ q75 _ _ (@Tropic.spot_intro q17 _ 13 _ 17
         (@Eq.refl (Hy ℝ) (Tropic.Op.mul q17 q31 g.val)) rfl) (@Eq.refl (Hy ℝ) (Tropic.Op.mul q17 q31 g.val)) (@Tropic.Step.cmp_link q17 q39 q4 _ q153 q74))) _ (@Tropic.Mag.weak q17 _ q47 q39 q5 _
         (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q4 _ q77 (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.leftMark _ _ _ _ q51)) :); have q192 := (fun (q156 : ¬Tropic.Cmp q17 q39 q31 q18) =>
         have q183 := (Tropic.X.D.small q17 true q31 true q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q173) (Tropic.X.NF.atom q17 q18) q156 :); have q186 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.negate _ _ _ _ _ q183 q182) q181 q185 :); have q188 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q172 q186 q187) q147 :); have q191 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (Hy ℝ)
         (Tropic.Op.mul q17 q31 g.val)) (Tropic.Step.sign_zero _ _ q188 q190) :); (Tropic.Step.cmp_link _ _ _ _ q153 q74 q191 :) :); have q195 := (fun (q193 : Tropic.Good q17 false false q31) => Tropic.Step.cmp_link _ _ _ _ q153 q74
         (@Tropic.Step.prod_left q17 q31 _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q17 q31 g.val)) q193) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 12 q31 17 rfl rfl) _ _ q87 (Classical.byContradiction q192) q195
         (Tropic.Mag.leftMark _ _ _ _ q51) :); have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ q47 q39 q4 _ q77 _ _ (@Tropic.spot_intro q17 _ 13 _ 17 (@Eq.refl (Hy ℝ) (Tropic.Op.mul q17 q31 g.val)) rfl) q153 q74
         (Tropic.Mag.leftMark _ _ _ _ q51)) _ q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q155 _ q197) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
         (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q45 q21 _ q198 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q199) :) :);
         have q213 := (Tropic.Step.prod_nz q17 q32 g.val q33 rfl q212 q81 :); have q214 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q17 _ 15 q32 17 rfl rfl) _ _ q75 _ _ (@Tropic.spot_intro q17 _ 16 q33 17 rfl rfl) rfl q213 :);
         have q215 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q214) _ (@Tropic.Mag.weak q17 _ q47 q39 q5 _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q4 _ q77 (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45)
         (Tropic.Mag.leftMark _ _ _ _ q51)) :); have q226 := (fun (q202 : Tropic.Cmp q17 q39 q4 q33) => have q222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ q47 q39 q4 _ q77 q33 _
         (@Tropic.spot_intro q17 _ 16 q33 17 rfl rfl) q202 q74 (Tropic.Mag.leftMark _ _ _ _ q51)) _ q221 :); have q223 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q215 _ q222) :);
         have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q45 q21 _ q223 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q58 q224) :) :); have q232 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q152 q201) (Tropic.X.D.small _ false _ false _ _ q228 q226) q231 :); have q239 := (fun
         (q115 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 |q11| q11)) => have q132 := (Tropic.X.D.good _ false q4 true _ _ q131 (@Tropic.Step.prod_left q17 _ _ _ q124 (@Tropic.Op.maxComp q17 q11 q123 q115)) :);
         have q236 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q132 q136) q232 q235 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45)
         (Tropic.X.D.doneNeg _ _ _ _ _ q236 q66 q237) :) :); have q240 := (Tropic.X.D.good _ false q11 true _ _ q158 (Classical.byContradiction q239) :); have q247 := (fun (q245 : Tropic.Good q17 false false q11) =>
         Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.prod_right q17 g.val q11 q4 rfl q245) :); have q258 := (fun (q243 : Tropic.Cmp q17 q39 q11 q31) => have q252 := (fun
         (q244 : ¬Tropic.Cmp q17 q39 q31 q18) => have q248 := (Tropic.X.D.plus _ _ _ _ _ _ q172 (@Tropic.X.D.plus q17 _ q31 _ _ _ (@Tropic.X.D.negate q17 _ q31 _ _ (@Tropic.X.D.small q17 _ q31 _ q18 _
         (Tropic.X.NF.atom q17 q18) q244) q182) q181 q185) q187 :); have q249 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.donePos _ _ _ _ q248 q147) (And.left (cost g)) :); (Tropic.Step.prod_nz _ _ _ _ rfl
         (Tropic.Step.cmp_link _ _ _ _ q243 q247) q81 (Tropic.Step.sign_zero _ _ q249 q250) :) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 12 q31 17 rfl rfl) _ _ q87 (Classical.byContradiction q252)
         (Tropic.Step.cmp_link _ _ _ _ q243 q247) (Tropic.Mag.leftMark _ _ _ _ q51) :); have q254 := (Tropic.Mag.plus _ _ _ _ q253 _ (@Tropic.Mag.weak q17 _ q47 q39 q11 _ q76 q31 _ (@Tropic.spot_intro q17 _ 12 q31 17 rfl rfl) q243 q247
         (Tropic.Mag.leftMark _ _ _ _ q51)) :); have q255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 _ q47 _ (@Tropic.Mag.weak q17 _ q47 q39 q18 _ q87 _ _ q88 (Tropic.Step.cost_lb q17 q18) q85 (Tropic.Mag.leftMark _ _ _ _ q51)) _
         (@Tropic.Mag.weak q17 _ q47 q39 q5 _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q4 _ q77 (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.leftMark _ _ _ _ q51))) _ q254 :);
         have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q45 q21 _ (Tropic.Mag.plus _ _ _ _ q113 _ q255) (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q58 q256) :) :); have q263 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q240 q242) (Tropic.X.D.small _ false _ false _ _ q147 q258) q262 :); have q272 := (fun
         (q114 : ¬Tropic.Cmp q17 q39 q11 q18) => have q264 := (Tropic.X.D.small q17 false q11 false q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q173) (Tropic.X.NF.atom q17 q18) q114 :);
         have q267 := (Tropic.X.D.plus _ _ _ _ _ _ q264 (Tropic.X.D.good _ _ q11 _ _ _ q177 q265) q266 :); have q270 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q263 q267 q269) (Tropic.X.NF.atom q17 q11) :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.prod_right q17 g.val q11 q4 rfl q270) :) :); have q273 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ q87
         (Classical.byContradiction q272) q247 (Tropic.Mag.leftMark _ _ _ _ q51) :); have q274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ q47 q39 q5 _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q4 _ q77
         (Classical.byContradiction q73) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.leftMark _ _ _ _ q51)) _ q273 :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ q47 q39 q18 _ q87 _ _ q88 (Tropic.Step.cost_lb q17 q18) q85
         (Tropic.Mag.leftMark _ _ _ _ q51)) _ q274 :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) q45 q21 _ (Tropic.Mag.plus _ _ _ _ q113 _ q275) (@Tropic.checked q17 _ _ 17 rfl
         (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q276) :)
       have q279 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q278)
       have q280 := @Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q19 q25) (@Iff.refl _) q279
       have q282 := Tropic.Op.scaleMul _ q19 q2 q3 _ _ rfl (Tropic.Op.oneRow q17)
       let q283 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) q60)
       have q284 := @Cash.Proof.preR _ (Tropic.X.NF.setup q17) q8 _ _ _ 1 q63
       have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
       have q286 := Tropic.X.NF.mul q17 g.val q8 q2 q61 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) q283
         (@Eq.refl (Hy ℝ) q2) (Tropic.X.NF.atom q17 g.val) (Tropic.X.NF.atom q17 q8) q285
       have q287 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) q60)
       have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 (@Eq.refl Bool true)
       have q289 := Tropic.X.NF.scale q17 q2 q3 q283 q283 0 1 0 0 (@Eq.refl Bool true) q282 q286 q288
       have q290 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q283 q62
       have q291 := Tropic.X.NF.add q17 q3 q5 q6 q283 q62 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q62 q283) rfl q289 q71 q290
       have q292 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q62 q283
       have q293 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q283
       have q294 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q295 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q294 q293
       have q296 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q295 q292
       have q297 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q6 q26) q291 (Tropic.X.NF.atom q17 q26) q296
       let q306 := Tropic.Op.neg q17 q8
       have q307 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q308 := Tropic.X.NF.sub _ (Tropic.Step.zero q17) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q17)) _ _ (Tropic.Op.negRow q17 q8) rfl (Tropic.X.NF.atom q17 q8) q307
       have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q310 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q311 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q309 q310
       have q312 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (|q8|) q306) (Tropic.X.NF.atom q17 (|q8|)) q308 q311
       have q314 := Tropic.Op.aliasEq q17 (hintCast |ieval v i|) (|q8|) (Cash.NSARules.int_abs (ieval v i))
       have q315 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))
       have q316 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
       have q317 := Tropic.X.NF.scale q17 (|q8|) (hintCast |ieval v i|) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) 0 1 0 0 rfl q314
         (Tropic.X.NF.atom q17 (|q8|)) q316
       have q318 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q145 q310
       have q319 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (hintCast |ieval v i|) q30) q317 q144 q318
       have q330 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                               q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                               (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 23 q8 17 rfl rfl
       have q331 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                               q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                               (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 25 q36 17 rfl rfl
       have q334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q307 q310
       have q335 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 (|q8|) q8) (Tropic.X.NF.atom q17 (|q8|)) (Tropic.X.NF.atom q17 q8) q334
       have q336 := Tropic.X.D.good _ true q36 false _ _ q335 (Tropic.Op.maxX q17 q8 q306)
       have q337 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))
       have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q337 rfl
       have q339 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q315 rfl
       have q340 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q341 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q338 q339 q340
       have q342 := Tropic.X.D.good _ true q36 false _ _ q312 (Tropic.Op.maxY q17 q8 q306)
       have q343 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q17) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q337 rfl
       have q344 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q345 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ q343 q339 q344
       have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q347 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
       have q348 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q346 q347 q310
       have q349 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q336 q341) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q342 q345) q348
       have q351 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q354 := Tropic.X.Map.weak q17 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|ieval v i|) (hnatCast cap)
       have q355 := @Iff.mp _ (Tropic.Good q17 true true q36) q354 (ov i)
       have q356 := Tropic.Step.prod_sign _ _ _ _ rfl _ false q355 (And.left (cost g))
       have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q365 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q145 q364 q133
       have q367 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q364 q175
       have q368 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q369 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q367 q368
       have q377 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q378 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q179 q377
       have q384 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q307 q364 q133
       have q385 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) (|q8|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q386 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q385 q184
       have q387 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q388 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q386 q387
       have q391 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q145 q377
       have q394 := fun (q300 : ¬Tropic.Cmp q17 (Scale.v G) q3 q19) => have q304 := (fun (q301 : ¬Tropic.Cmp q17 q39 q3 q2) => have q302 := (Tropic.X.D.small q17 false q3 false q2 q283 q286 q301 :); (Tropic.Step.cmp_z _ _ _ _ q300
         (Tropic.X.D.donePos _ _ _ _ q302 q289) :) :); have q323 := (fun (q321 : Tropic.Good q17 false false g.val) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300)
         (Tropic.Step.prod_left q17 g.val q8 q2 rfl q321) :); have q324 := (Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ q38 (And.right (cost g)) q323 q110 :); have q325 := (Tropic.Mag.plus _ _ _ _ q324 _ (@Tropic.Mag.marked q17 _ q47 q18 _ q88
         (@Tropic.Mag.rightMark q17 q47 q39 q18 q51)) :); have q326 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q17 _ q47 _ (@Tropic.Mag.ofMul q17 _ _ _ q75 q8 _ (@Tropic.spot_intro q17 _ 23 q8 17 rfl rfl) q2 _
         (@Tropic.spot_intro q17 _ 24 q2 17 (@Eq.refl (Hy ℝ) q2) rfl) (@Eq.refl (Hy ℝ) q2) (@Tropic.Step.cmp_link q17 q39 q3 q2 (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300)))) _ q325 :); have q329 := (fun
         (q327 : Tropic.Good q17 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300) (Tropic.Step.prod_right q17 g.val q8 q2 rfl q327) :); have q363 := (fun
         (q320 : Tropic.Cmp q17 q39 q8 q36) => have q332 := (Tropic.Mag.weak _ _ _ _ _ _ q330 _ _ q331 q320 q329 (Tropic.Mag.leftMark _ _ _ _ q51) :); have q358 := (fun (q333 : ¬Tropic.Cmp q17 q39 q36 q18) =>
         have q350 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q17 _ q36 _ _ (@Tropic.X.D.small q17 _ q36 _ q18 _ (Tropic.X.NF.atom q17 q18) q333) q182) (@Tropic.X.D.negate q17 _ q36 _ _
         (@Tropic.X.D.good q17 _ q36 _ _ _ q177 q178) q180) q185 :); have q352 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q349 q350 q351) q319 :); have q353 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false q352 (And.left
         (cost g)) :); (Tropic.Step.prod_nz _ _ _ _ rfl (Tropic.Step.cmp_link _ _ _ _ q320 q329) q323 (Tropic.Step.sign_zero _ _ q353 q356) :) :); have q359 := (Tropic.Mag.weak _ _ _ _ _ _ q331 _ _ q87 (Classical.byContradiction q358)
         (Tropic.Step.cmp_link _ _ _ _ q320 q329) (Tropic.Mag.leftMark _ _ _ _ q51) :); have q360 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q17 _ q47 _ (@Tropic.Mag.weak q17 _ q47 q39 q18 _ q87 _ _ q88 (Tropic.Step.cost_lb q17 q18) q85
         (Tropic.Mag.leftMark _ _ _ _ q51)) _ (@Tropic.Mag.weak q17 _ q47 q39 q3 _ (@Tropic.spot_intro q17 _ 22 q3 17 rfl rfl) q2 _ (@Tropic.spot_intro q17 _ 24 q2 17 (@Eq.refl (Hy ℝ) q2) rfl) (Classical.byContradiction q304)
         (Tropic.Step.cmp_z _ _ _ _ q300) (Tropic.Mag.leftMark _ _ _ _ q51))) _ (Tropic.Mag.plus _ _ _ _ q332 _ q359) :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 22 q3 17 rfl rfl) q300 q21 _
         (Tropic.Mag.plus _ _ _ _ q326 _ q360) (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q361) :) :); have q366 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.small _ false _ true _ _ q319 q363) q365 :); have q374 := (fun (q370 : Tropic.Cmp q17 q39 q8 q18) => have q371 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ q47 q39 q18 _ q87 _ _ q88
         (Tropic.Step.cost_lb q17 q18) q85 (Tropic.Mag.leftMark _ _ _ _ q51)) _ (@Tropic.Mag.plus q17 _ q47 _ (@Tropic.Mag.weak q17 _ q47 q39 q3 _ (@Tropic.spot_intro q17 _ 22 q3 17 rfl rfl) q2 _ (@Tropic.spot_intro q17 _ 24 q2 17 (@Eq.refl
         (Hy ℝ) q2) rfl) (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300) (Tropic.Mag.leftMark _ _ _ _ q51)) _ (@Tropic.Mag.weak q17 _ q47 q39 q8 _ q330 q18 _ q87 q370 q329 (Tropic.Mag.leftMark _ _ _ _ q51))) :);
         have q372 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 22 q3 17 rfl rfl) q300 q21 _ (Tropic.Mag.plus _ _ _ _ q326 _ q371) (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q58 q372) :) :); have q375 := (Tropic.X.D.small q17 false q8 true q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q173) (Tropic.X.NF.atom q17 q18) q374 :);
         have q376 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q375 q182) (@Tropic.X.D.negate q17 _ q8 _ _ (@Tropic.X.D.good q17 _ q8 _ _ _ q177 q265) q180) q185 :); have q382 := (fun (q305 : ¬Tropic.Good q17 false false
         (Tropic.Op.sub q17 |q8| q8)) => have q313 := (Tropic.X.D.good _ false q8 false _ _ q312 (Tropic.Op.maxComp q17 q8 q306 q305) :); have q379 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q313 q366 q369) q376 q378 :);
         have q380 := (Tropic.X.D.donePos _ _ _ _ q379 (Tropic.X.NF.atom q17 q8) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300) (Tropic.Step.prod_right q17 g.val q8 q2 rfl q380) :) :);
         have q383 := (Tropic.X.D.good _ false q8 true _ _ q335 (Classical.byContradiction q382) :); have q389 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q383 q384) (Tropic.X.D.small _ false _ false _ _ q319 q363) q388 :);
         have q390 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.small q17 _ q8 _ q18 _ (Tropic.X.NF.atom q17 q18) q374) (@Tropic.X.D.good q17 _ q8 _ _ _ q177 q265) q266 :); have q392 := (Tropic.X.D.donePos _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q389 q390 q391) (Tropic.X.NF.atom q17 q8) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304) (Tropic.Step.cmp_z _ _ _ _ q300) (Tropic.Step.prod_right q17 g.val q8 q2 rfl q392) :)
       have q395 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q394)
       have q396 := @Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q19 q35) (@Iff.refl _) q395
       let q403 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))
       let q418 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403) q283
       have q419 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q403 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q420 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q283
       have q421 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q419 q420
       have q422 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q3 q27) q289 (Tropic.X.NF.atom q17 q27) q421
       have q424 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q17) q62 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403)
       have q425 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403) q62) q283
       have q426 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q424 q425
       have q427 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) q403 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q428 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) q62
       have q429 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q427 q428
       have q430 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q429 q292
       have q439 := fun (q299 : ¬Tropic.Cmp q17 (Scale.v G) q6 q19) => have q402 := (fun (q398 : Tropic.Cmp q17 q39 q6 q27) => have q399 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q17 _ _ _ q27 _
         (@Tropic.spot_intro q17 _ 20 q27 17 rfl rfl) q19 _ q38 (@Tropic.X.G.upper q17 _ q27 (@XRTrop.val G q10) (@Eq.refl Bool true)) (@Tropic.Step.cmp_link q17 q39 q6 q27 q398 (@Tropic.Step.cmp_z q17 _ q6 q19 q299))
         (Tropic.Mag.rightMark _ _ _ _ q40)) _ (@Tropic.Mag.weak q17 _ _ q39 q6 _ (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q27 _ (@Tropic.spot_intro q17 _ 20 q27 17 rfl rfl) q398 (@Tropic.Step.cmp_z q17 _ q6 q19 q299)
         (@Tropic.Mag.leftMark q17 _ q39 _ q40)) :); have q400 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q299 q21 _ q399 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q400) :) :); have q404 := (Tropic.X.D.small q17 false q6 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q403) (Tropic.X.NF.atom q17 q27) q402 :);
         have q416 := (fun (q405 : Tropic.Cmp q17 q39 q6 q4) => have q409 := (fun (q406 : ¬Tropic.Cmp q17 q39 q4 q5) => have q407 := (Tropic.X.D.small q17 false q4 false q5 q62 q71 q406 :); (Tropic.Step.cmp_link _ _ _ _ q405
         (Tropic.Step.cmp_z _ _ _ _ q299) (Tropic.X.D.donePos _ _ _ _ q407 q66) :) :); have q410 := (Tropic.Step.cmp_link _ _ _ _ q405 (Tropic.Step.cmp_z _ _ _ _ q299) :); have q411 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q409) q410 :); have q412 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) _ _ q38 (Classical.byContradiction q278) q411 (Tropic.Mag.rightMark _ _ _ _ q40) :);
         have q413 := (Tropic.Mag.plus _ _ _ _ q412 _ (@Tropic.Mag.plus q17 _ _ _ (@Tropic.Mag.weak q17 _ _ q39 q4 _ q77 q5 _ (@Tropic.spot_intro q17 _ 8 q5 17 rfl rfl) (Classical.byContradiction q409) q410
         (@Tropic.Mag.leftMark q17 _ q39 _ q40)) _ (@Tropic.Mag.weak q17 _ _ q39 q6 _ (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q4 _ q77 q405 (Tropic.Step.cmp_z _ _ _ _ q299) (@Tropic.Mag.leftMark q17 _ q39 _ q40))) :);
         have q414 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q299 q21 _ q413 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q44 q414) :) :); have q417 := (Tropic.X.D.small q17 false q6 false q4 q62 q66 q416 :); have q433 := (fun (q397 : ¬Tropic.Cmp q17 q39 q6 q35) =>
         have q423 := (Tropic.X.D.small q17 false q6 false q35 q418 q422 q397 :); have q431 := (Tropic.X.D.plus _ _ _ _ _ _ q404 (Tropic.X.D.plus _ _ _ _ _ _ q417 q423 q426) q430 :); (Tropic.Step.cmp_z _ _ _ _ q299
         (Tropic.X.D.donePos _ _ _ _ q431 q291) :) :); have q434 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q433) (Tropic.Step.cmp_z _ _ _ _ q299) :); have q435 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q17 q39
         (Scale.v G)) _ _ _ (@Tropic.spot_intro q17 _ 21 q35 17 rfl rfl) _ _ q38 q396 q434 :); have q436 := (Tropic.Mag.plus _ _ _ _ q435 _ (@Tropic.Mag.weak q17 _ _ q39 q6 _ (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q35 _
         (@Tropic.spot_intro q17 _ 21 q35 17 rfl rfl) (Classical.byContradiction q433) (Tropic.Step.cmp_z _ _ _ _ q299) (@Tropic.Mag.leftMark q17 _ q39 _ q40)) :); have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
         (@Tropic.spot_intro q17 _ 19 q6 17 rfl rfl) q299 q21 _ q436 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q437) :)
       have q440 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q439)
       have q441 := @Iff.mp _ (¬Tropic.Cmp q17 (Scale.v G) q19 q34) (@Iff.refl _) q440
       have q446 := Tropic.spot_intro q17 ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h =>
                                               q28) (Tropic.fork q17 4 (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17
                                               (Q 509000000)) fun h => q5)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18
         (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val) (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34)))
         (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27) fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h =>
         q36)))) }) 3 q28 17 rfl rfl
       have q452 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) q60) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q453 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q452 q294 q133
       have q454 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q134 q453 q133
       have q460 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) q62
       have q461 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q462 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q461 q460
       have q463 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q5 q24) q71 (Tropic.X.NF.atom q17 q24) q462
       have q465 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403) q62
       have q466 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) q283 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q467 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403) q62) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q283
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))))
       have q468 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q465 q466 q467
       have q470 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403)
       have q471 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q237 q470
       have q472 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q8 (nat_lit 1) q60) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q473 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q474 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))))
       have q475 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q472 q473 q474
       have q476 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) q403) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17)
         (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))))
       have q477 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q471 q475 q476
       have q478 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q403) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))
       have q479 := Tropic.X.NF.add q17 q27 q24 (q27 + q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q403) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) q403) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17)
         (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))) (@Eq.refl (Hy ℝ) (q27 + q24)) (Tropic.X.NF.atom q17 q27) (Tropic.X.NF.atom q17 q24) q478
       have q480 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q481 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q17) _ _ _ _ _ q461 q480
       have q482 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q17))))
       have q483 := @Cash.Proof.both _ (Tropic.X.NF.setup q17) _ _ _ _ _ _ _ q419 q481 q482
       have q484 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q17 q26 (q27 + q24)) (Tropic.X.NF.atom q17 q26) q479 q483
       have q491 := fun (q1 : ¬q7 = q14) => have q444 := (fun (q442 : Tropic.Good q17 false false q28) => q1 (@Iff.mpr _ _ (@RTrop.eq G q7 q14) (@Iff.mpr _ _ (@Tropic.Op.eqSub q17 q26 _) q442)) :); have q445 := (Tropic.X.G.lower _ _ _
         (@Tropic.X.G.sub q17 _ q26 _ q28 (@XRTrop.val G q7) (@XRTrop.val G q14) (@Tropic.Op.subRow q17 q26 _)) rfl q444 :); have q447 := (Tropic.Mag.weak q17
         ({ base := 17, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Q 510000000) fun h => q25)) (Tropic.fork q17 3 (fun h => q28) (Tropic.fork q17 4
              (fun h => q29) fun h => Scale.v (QS 509000000)))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => Q 509000000) (Tropic.fork q17 7 (fun h => Tropic.Step.cost q17 (Q 509000000)) fun h => q5)) (Tropic.fork q17 10
              (Tropic.fork q17 9 (fun h => g.val) fun h => Tropic.Step.cost q17 q18) (Tropic.fork q17 11 (fun h => q18) fun h => q31)))) (Tropic.fork q17 18 (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Tropic.Op.mul q17 q31 g.val)
         (Tropic.fork q17 14 (fun h => q4) fun h => q32)) (Tropic.fork q17 16 (fun h => q33) (Tropic.fork q17 17 (fun h => q11) fun h => q34))) (Tropic.fork q17 21 (Tropic.fork q17 19 (fun h => q6) (Tropic.fork q17 20 (fun h => q27)
         fun h => q35)) (Tropic.fork q17 23 (Tropic.fork q17 22 (fun h => q3) fun h => q8) (Tropic.fork q17 24 (fun h => q2) fun h => q36)))) }) (Tropic.Mag.join q17 q39 (Scale.v G)) (Scale.v G) q19 (Tropic.Pack.spot (Nat.pow 17 0)) q38 q28
         (Tropic.Pack.spot (Nat.pow 17 3)) q446 q445 q21 (Tropic.Mag.rightMark _ _ _ _ q40) :); have q451 := (fun (q298 : Tropic.Cmp q17 q39 q28 q34) => have q448 := (Tropic.Mag.plus _ _ _ _ q447 _
         (@Tropic.Mag.weak q17 _ _ q39 q28 _ q446 q34 _ (@Tropic.spot_intro q17 _ 18 q34 17 rfl rfl) q298 q444 (@Tropic.Mag.leftMark q17 _ q39 _ q40)) :); have q449 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q17 _ 18 q34 17 rfl rfl) _ _ q38 q441 (Tropic.Step.cmp_link _ _ _ _ q298 q444) _ q448 (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q449) :) :);
         have q455 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q297 q451) q454 :); have q459 := (fun (q456 : Tropic.Cmp q17 q39 q28 q35) => have q457 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q17 _ 21 q35 17 rfl rfl) _ _ q38 q396 (Tropic.Step.cmp_link _ _ _ _ q456 q444) _ (@Tropic.Mag.plus q17 _ _ _ q447 _ (@Tropic.Mag.weak q17 _ _ q39 q28 _ q446 q35 _
         (@Tropic.spot_intro q17 _ 21 q35 17 rfl rfl) q456 q444 (@Tropic.Mag.leftMark q17 _ q39 _ q40))) (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q457) :) :);
         have q487 := (fun (q281 : ¬Tropic.Cmp q17 q39 q28 q25) => have q464 := (Tropic.X.D.small q17 false q28 false q25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q17) q62 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q17) (⟨0, 1, 0⟩)
         (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q17) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q17))))) q463 q281 :); have q469 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.small _ false _ false _ _ q422 q459) q464 q468 :); have q485 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q455 q469 q477) q484 :); have q486 := (@Iff.mpr (q26 = Scale.R.val q14)
         (Tropic.Good q17 false false q28) (@Tropic.Op.eqSub q17 q26 _) q485 :); (q1 (Iff.mpr (@RTrop.eq G q7 q14) q486) :) :); have q488 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q487) q444 :);
         have q489 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q17 _ 2 q25 17 rfl rfl) _ _ q38 q280 q488 _ (@Tropic.Mag.plus q17 _ _ _ q447 _ (@Tropic.Mag.weak q17 _ _ q39 q28 _ q446 q25 _
         (@Tropic.spot_intro q17 _ 2 q25 17 rfl rfl) (Classical.byContradiction q487) q444 (@Tropic.Mag.leftMark q17 _ q39 _ q40))) (@Tropic.checked q17 _ _ 17 rfl (@Eq.refl Bool true)) :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q489) :)
       exact Classical.byContradiction q491)
    rw [c,add_mul] at a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Ray.pair (cell d g u plus i) Z
     let q3 := Ray.pair (cell d g v plus i) Z + Ray.pair (cell d g w plus i) Z
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := q2 - q3
     let q9 := Scale.res G (sign plus * (g.val * hintCast (ieval w i))) * Ray.pair (X d (ipair live i) plus) Z
     let q10 := Scale.res G (sign plus * (g.val * hintCast (ieval v i))) * Ray.pair (X d (ipair live i) plus) Z
     have q11 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 2 q8 23 rfl rfl
     have q12 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 5 q3 23 rfl rfl
     have q13 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 6 q2 23 rfl rfl
     have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q6 q2 q3)
     have q15 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 7 q10 23 rfl rfl
     have q16 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 8 q9 23 rfl rfl
     have q17 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 9 (q10 + q9) 23 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Scale.R G) (q10 + q9))
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 23 rfl rfl) rfl)) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 11 _ 23 rfl rfl) q10 _ q15 _ _ (@Tropic.spot_intro q6 _ 3 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10))) _
       (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) q9 _ q16 _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 10 _ 23 rfl rfl) _ _ q17 q2 _ q13 (@Tropic.Op.subRow q6 q2 _)) _ q21
     have q23 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
     have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) (Ray.pair (cell d g w plus i) Z - q9)) (@Iff.refl _) (@cell_pair _ qi1 _ _ _ _ _ _ g plus i ow z)
     have q29 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 10 (q2 - (q10 + q9)) 23 rfl rfl
     have q30 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 1 (Tropic.Step.one q6) 23 rfl rfl
     have q31 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) (q2 - (q10 + q9))) (@Iff.refl _) a
     have q33 := Tropic.checked q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                        (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q10)
       fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q40 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 11 (Ray.pair (cell d g v plus i) Z - q10) 23 rfl rfl
     have q41 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                           (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h =>
       q10) fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) 0 (Ray.pair (cell d g w plus i) Z - q9) 23 rfl rfl
     have q47 := Tropic.checked q6 ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3
                                        (fun h => Ray.pair (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q10)
       fun h => q9)) (Tropic.fork q6 9 (fun h => q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q49 := fun (q1 : ¬AlmostEq (peak G) q2 q3) => have q26 := (fun (q25 : ¬Tropic.Cmp q6 (Scale.res G (Scale.v polish)) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q35 := (fun (q24 : Tropic.Cmp q6 q7 q8 (q2 - (q10 + q9))) => have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ _ _ q30 q8 _ q11
       (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q11 _ _ q29 q24 q28 (@Tropic.Mag.twoMark q6 _)) :);
       have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 (Tropic.Step.cmp_link _ _ _ _ q24 q28) _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q35) :); have q39 := (fun (q37 : Tropic.Cmp q6 q7 q8 (Ray.pair (cell d g v plus i) Z - q10)) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 11 _ 23 rfl rfl) _ _ q30 (@Iff.mp _ _ (@Iff.refl _) (@cell_pair G qi1 κ C E d v Z g _ i ov z)) (@Tropic.Step.cmp_link q6 q7 q8 _ q37 q28) _ (@Tropic.Mag.plus q6 _ _ _
       (@Tropic.Mag.weak q6 _ _ _ _ _ q30 q8 _ q11 (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q11 _ _ (@Tropic.spot_intro q6 _ 11 _ 23 rfl rfl) q37 q28
       (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q44 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (Ray.pair (cell d g w plus i) Z - q9)) => have q42 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q39) (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q41 q4) :); (Tropic.Lin.finish q6
       ({ base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Ray.pair (cell d g w plus i) Z - q9) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Ray.pair
            (cell d g v plus i) Z) (Tropic.fork q6 4 (fun h => Ray.pair (cell d g w plus i) Z) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q10) fun h => q9)) (Tropic.fork q6 9 (fun h =>
       q10 + q9) (Tropic.fork q6 10 (fun h => q2 - (q10 + q9)) fun h => Ray.pair (cell d g v plus i) Z - q10))) }) false q8 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q6 _ 2 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q42) 0 (@Tropic.checked q6 _ _ 23 rfl rfl) q28 :) :);
       have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28 :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ _ _ q30 q8 _ q11 (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27)
       (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q7 q8 _ q11 _ _ q41 (Classical.byContradiction q44) q28 (@Tropic.Mag.twoMark q6 _)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q30 q27 q45 _ q46 q47 :);
       (Tropic.Mag.finish _ _ q48 :)
     exact Classical.byContradiction q49)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.pair (Deck.line d g u plus N) Z
   let q3 := Deck.line d g v plus N
   let q4 := Deck.line d g w plus N
   let q5 := Ray.pair (q3 + q4) Z
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := q2 - q5
   have q11 := @instSmallBankOfDeep _ qi1
   let q12 := Scale.sum fun i => Ray.pair (cell d g w plus i) Z
   let q13 := Scale.sum fun i => Ray.pair (cell d g v plus i) Z
   let q14 := Scale.sum fun i => Ray.pair (cell d g u plus i) Z
   have q15 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 2 q10 31 rfl rfl
   have q16 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 3 q5 31 rfl rfl
   have q17 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 4 q2 31 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Tropic.Op.subRow q8 q2 q5)
   have q19 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 5 q13 31 rfl rfl
   have q20 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 6 q12 31 rfl rfl
   have q21 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 7 (q13 + q12) 31 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (@Eq.refl (Scale.R G) (q13 + q12))
   have q23 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 8 _ 31 rfl rfl) _ _ q21 q14 _ (@Tropic.spot_intro q8 _ 9 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 _))) _
     (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 12 _ 31 rfl rfl) rfl)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 12 _ 31 rfl rfl) q5 _ q16 (@Tropic.Op.subRow q8 q5 _)) _ (@Tropic.Lin.rzNeg q8 _ _
     (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 14 _ 31 rfl rfl) q14 _ (@Tropic.spot_intro q8 _ 9 q14 31 rfl rfl) q2 _ q17 (@Tropic.Op.subRow q8 q2 q14)))
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 15 _ 31 rfl rfl) q13 _ q19 _ _ (@Tropic.spot_intro q8 _ 10 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q13)) _
     (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 0 _ 31 rfl rfl) q12 _ q20 _ _ (@Tropic.spot_intro q8 _ 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q12)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24) _ q26
   have q31 := @Bay.Score.eq _ _ _ _ _ _ _ q11 _ _ (@sheet _ qi1 _ _ _ _ p g w plus) _ z
   have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.res G (Scale.v polish)) (Tropic.Step.one q8) (Ray.pair q4 Z - q12)) (@Iff.refl _) q31
   have q34 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 8 (q14 - (q13 + q12)) 31 rfl rfl
   have q35 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 1 (Tropic.Step.one q8) 31 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.res G (Scale.v polish)) (Tropic.Step.one q8) (q14 - (q13 + q12))) (@Iff.refl _) k
   have q38 := Tropic.checked q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                      (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q14 - (q13 + q12))
     fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z)) (Tropic.fork q8 14
     (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q44 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 13 (q5 - (Ray.pair q3 Z + Ray.pair q4 Z)) 31 rfl rfl
   have q46 := Tropic.Lin.ofZero _ _ false q10 _ q27
   have q50 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 14 (q2 - q14) 31 rfl rfl
   have q54 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 15 (Ray.pair q3 Z - q13) 31 rfl rfl
   have q55 := Tropic.spot_intro q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                         (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
     q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z))
     (Tropic.fork q8 14 (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) 0 (Ray.pair q4 Z - q12) 31 rfl rfl
   have q63 := Tropic.checked q8 ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5))
                                      (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q14 - (q13 + q12))
     fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z) fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z)) (Tropic.fork q8 14
     (fun h => q2 - q14) fun h => Ray.pair q3 Z - q13))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q65 := fun (q1 : ¬AlmostEq (peak G) q2 q5) => have q30 := (fun (q29 : ¬Tropic.Cmp q8 (Scale.res G (Scale.v polish)) (Tropic.Step.one q8) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q40 := (fun (q28 : Tropic.Cmp q8 q9 q10 (q14 - (q13 + q12))) => have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q35 q10 _ q15
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q9 q10 _ q15 _ _ q34 q28 q33 (@Tropic.Mag.twoMark q8 _)) :);
     have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 (Tropic.Step.cmp_link _ _ _ _ q28 q33) _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q43 := (fun (q41 : Tropic.Cmp q8 q9 q10 (q5 - (Ray.pair q3 Z + Ray.pair q4 Z))) =>
     have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 13 _ 31 rfl rfl) _ _ q35 (@Iff.mp _ _ (@Iff.refl _) (@Bay.Span.add_pair G κ C E _ q4 q3 Z _ wc vc z)) (@Tropic.Step.cmp_link q8 q9 q10 _ q41 q33) _
     (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q35 q10 _ q15 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q9 q10 _ q15 _ _
     (@Tropic.spot_intro q8 _ 13 _ 31 rfl rfl) q41 q33 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q34 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q44 q43) :); have q49 := (fun (q47 : Tropic.Cmp q8 q9 q10 (q2 - q14)) =>
     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 14 _ 31 rfl rfl) _ _ q35 (@Iff.mp _ _ (@Iff.refl _) (@Bay.Score.eq G κ C E _ _ _ q11 _ _ (@sheet G qi1 κ C E d p g u _) Z z))
     (@Tropic.Step.cmp_link q8 q9 q10 _ q47 q33) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q35 q10 _ q15 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q8 _)) _
     (@Tropic.Mag.weak q8 _ _ q9 q10 _ q15 _ _ (@Tropic.spot_intro q8 _ 14 _ 31 rfl rfl) q47 q33 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q53 := (fun
     (q51 : Tropic.Cmp q8 q9 q10 (Ray.pair q3 Z - q13)) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 15 _ 31 rfl rfl) _ _ q35 (@Iff.mp _ _ (@Iff.refl _) (@Bay.Score.eq G κ C E _ _ _ q11 _ q3
     (@sheet G qi1 κ C E d p g v _) Z z)) (@Tropic.Step.cmp_link q8 q9 q10 _ q51 q33) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q35 q10 _ q15 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32)
     (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q9 q10 _ q15 _ _ (@Tropic.spot_intro q8 _ 15 _ 31 rfl rfl) q51 q33 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :);
     have q60 := (fun (q6 : ¬Tropic.Cmp q8 q9 q10 (Ray.pair q4 Z - q12)) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q54 q53) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q55 q6) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q50 q49) _ q56 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q45) _ q57 :); (Tropic.Lin.finish q8
     ({ base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Ray.pair q4 Z - q12) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q5)) (Tropic.fork q8 5 (Tropic.fork q8 4
          (fun h => q2) fun h => q13) (Tropic.fork q8 6 (fun h => q12) fun h => q13 + q12))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q14 - (q13 + q12)) fun h => q14) (Tropic.fork q8 10 (fun h => Ray.pair q3 Z)
     fun h => Ray.pair q4 Z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ray.pair q3 Z + Ray.pair q4 Z) fun h => q5 - (Ray.pair q3 Z + Ray.pair q4 Z)) (Tropic.fork q8 14 (fun h => q2 - q14) fun h =>
     Ray.pair q3 Z - q13))) }) false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q8 _ 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
     (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) q58 0 (@Tropic.checked q8 _ _ 31 rfl rfl) q33 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q33 :);
     have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q35 q10 _ q15 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q9 q10 _ q15 _ _ q55
     (Classical.byContradiction q60) q33 (@Tropic.Mag.twoMark q8 _)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ q35 q32 q61 _ q62 q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
