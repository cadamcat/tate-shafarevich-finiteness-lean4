-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Wake
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drag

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

open Grid
variable {A : NSA.Obj.{0}} [locTier.Small A]

theorem furnish (g : Menu A) (small : locTier.Mod (HFinset.card g)) :
    ∃ f : File, ∀ n : ℕˢ, n ≤ extent →
      ∃ u : Grid A Sheet Col Row Reed, HFinset.card (on u) = n ∧
        (∀ k i, site u k i ∈ deck) ∧
        ∀ p ∈ g, ∃ c, f c = push u p := by
  have a : extent * hcard A ≤ HFinset.card deck := by
    rw [deck_card]; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := extent * hcard A
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Q 509999900
                     let q7 := Tropic.Step.zero q5
                     have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                     let q10 := Tropic.Step.one q5
                     have q11 := Tropic.Step.cmp_link q5 (Scale.v locTier) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                     let q12 := Tropic.Step.two q5
                     let q13 := Slack 700000001
                     let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) (Q 509999999)) q13
                     have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                     have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                     let q17 := Tropic.Step.cost q5 (Scale.v locTier)
                     let q18 := Slack 700000000
                     let q19 : (Hy ℝ) := hnatCast extent
                     let q20 : (Hy ℝ) := hnatCast (hcard A)
                     let q21 := q19 * q20
                     let q22 : (Hy ℝ) := hnatCast bank
                     let q23 := q22 ^ 2
                     let q24 := q13 * q23
                     let q25 := Tropic.Op.pow q5 q22 1
                     let q26 : (Hy ℝ) := hnatCast Current.base ^ 3
                     have q27 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 4 (Tropic.Step.cost q5 q6) 25 rfl rfl
                     have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q16) _ (@Tropic.Mag.weak q5 _ q14 q12 q6 _ (@Tropic.spot_intro q5 _ 3 q6 25 rfl rfl) _ _ q27 (@Tropic.Step.cost_lb q5 q6) q9
                       (@Tropic.Mag.leftMark q5 q14 q12 q6 (Tropic.Mag.leftMark _ _ _ _ q15)))
                     have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q10 25 rfl rfl))) _ q28
                     have q30 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 1 q10 25 rfl rfl
                     have q31 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 3 q6 25 rfl rfl
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q6 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                     have q33 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7 (fun h =>
                                                        q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h => q21))
                       (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q32 q11 _ q29 q33
                     have q35 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999999 rfl
                     have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 509999999) q10) (@Iff.refl _) (Q_gap q35)
                     have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                     have q38 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 5 (Q 509999999) 25 rfl rfl
                     have q39 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 6 (Tropic.Step.cost q5 (Q 509999999)) 25 rfl rfl
                     have q40 := Tropic.Mag.weak _ _ _ q12 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q36) q37
                     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q14 _ _ (@Tropic.spot_intro q5 _ 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ _ q15)) _ q40
                     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q41
                     have q43 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7 (fun h =>
                                                        q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h => q21))
                       (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
                     have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q38 q36 q11 _ q42 q43
                     have q45 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q13 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q48 := fun (q46 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q7 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q13 true q46)
                     have q49 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 7 q13 25 rfl rfl
                     have q50 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                           (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 8 (Tropic.Step.cost q5 q13) 25 rfl rfl
                     have q51 := Tropic.Mag.weak _ _ _ q12 _ _ q49 _ _ q50 (Tropic.Step.cost_lb q5 q13) q48 q37
                     have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q14 q13 _ (@Tropic.spot_intro q5 _ 8 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q13 (Tropic.Mag.rootMark q5 q14))) _ q51
                     have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q52
                     have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (@Tropic.spot_intro q5 _ 7 q13 25 rfl rfl) q45 q11 _ q53 (@Tropic.checked q5 _ _ 25 rfl rfl)
                     have q55 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q44) q54
                     let q57 := Tropic.Op.sub q5 (hnatCast q2) (hnatCast short)
                     have q58 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q2 short
                     let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q60 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                     have q61 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q19 _ _ _ 1 q60
                     have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                     have q63 := Tropic.X.NF.mul q5 q19 q20 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q59 (@Eq.refl (Hy ℝ) q21)
                       (Tropic.X.NF.atom q5 q19) (Tropic.X.NF.atom q5 q20) q62
                     have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q66 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                     have q67 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 1 1 q66
                     have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                     have q69 := Tropic.X.NF.mul _ q22 q22 q23 _ _ _ (Tropic.Op.powTwo q5 q22) (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q22) q68
                     have q70 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 1 2 q66
                     have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                     have q72 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q22)
                     let q73 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                     have q74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q73
                     have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                     have q76 := Tropic.X.NF.scale q5 q22 q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q73) 0 1 0 0 rfl q72 (Tropic.X.NF.atom q5 q22) q75
                     have q77 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q22 1 2) q76 q69 q71
                     have q78 := Tropic.Step.square q5 q22 q23 (Tropic.Op.powTwo q5 q22)
                     have q79 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q5 q22 1 2) _ false (@Tropic.X.D.donePos q5 _ q25 _ (@Tropic.X.D.good q5 _ q25 _ q22 _ (Tropic.X.NF.atom q5 q22) (@Cash.NSARules.nat_nonneg _)) q76) q78
                     have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q80 q81
                     have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast short) q26) (Tropic.X.NF.atom q5 (hnatCast short)) q77 q82
                     have q84 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q26) short_cast)
                     have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q86 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q85 q81
                     have q87 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q57 false _ _ q77 q79) (Tropic.X.D.good _ _ q57 _ _ _ q83 q84) q86
                     have q88 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short)
                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                     have q90 := Tropic.Op.subRow q5 (hnatCast q2) (hnatCast short)
                     have q91 := Tropic.Op.aliasEq q5 (hnatCast q2) q21 (Cash.NSARules.nat_mul extent (hcard A))
                     have q92 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 (@Eq.refl Bool true)
                     have q94 := Tropic.X.NF.scale q5 q21 (hnatCast q2) q59 q59 0 1 0 0 (@Eq.refl Bool true) q91 q63 q93
                     have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q59
                     have q97 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q95 q96
                     have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ q90 q94 (Tropic.X.NF.atom q5 (hnatCast short)) q97
                     have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                     have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q99 q101 q100
                     have q109 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 10 q19 25 rfl rfl
                     have q110 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 11 q20 25 rfl rfl
                     have q111 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 12 q21 25 rfl rfl
                     have q119 := fun (q117 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q117)
                     have q125 := fun (q116 : Tropic.Cmp q5 q12 q17 q10) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q17 25 rfl rfl) _ _ q30 q116 q119 (Tropic.Mag.rootMark q5 q12) :);
                       have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q30))) _ q120 :); have q122 := (Tropic.Mag.forceMark _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 0 q17 25 rfl rfl) _ q121 (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q30 (@And.right _ _ (@QS_cmp _)) q9 q122 :);
                       have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q32 q11 _ q123 (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q124 :)
                     have q126 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 0 q17 25 rfl rfl
                     have q127 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 2 (Scale.v locTier) 25 rfl rfl
                     have q128 := Tropic.Mag.weak _ _ _ q12 _ _ q126 _ _ q127 (Tropic.Step.cost_ub _ _ q125) q119 q37
                     have q129 := Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.weak q5 _ q14 q6 _ _ q127 q10 _ q30 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q12 q17 _ (Tropic.Step.cost_ub _ _ q125) q119) q16)
                     have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q30))) _ q129
                     have q131 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q17 25 rfl rfl) _ q130 (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true))
                     have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q73)
                     have q137 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q135 q136
                     have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q22 q18) (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q18) q137
                     have q139 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q22 q18) base_cast)
                     have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q143 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q144 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q142 q143
                     have q148 := fun (q134 : ¬Tropic.Cmp q5 q12 q18 q22) => have q141 := (Tropic.X.D.small q5 true q18 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q73) (Tropic.X.NF.atom q5 q22) q134 :);
                       have q145 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q141 q140) (Tropic.X.D.good _ _ q18 _ _ _ q138 q139) q144 :); have q146 := (Tropic.X.D.doneNeg _ _ _ _ _ q145 (Tropic.X.NF.atom q5 q18) q135 :);
                       (@Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q7 q18) (@And.left _ _ (@Slack_growth _)) q146 :)
                     have q149 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 700000001 rfl
                     have q150 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q18 q10) (@Iff.refl _) (Slack_gap q149)
                     have q151 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) (Tropic.Step.cmp_z _ _ _ _ q150)
                     have q152 := Tropic.Step.prod_nz q5 q22 q22 q23 (Tropic.Op.powTwo q5 q22) q151 q151
                     have q153 := Tropic.Mag.ofMul _ _ _ _ q49 _ _ (@Tropic.spot_intro q5 _ 13 q23 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 14 q24 25 rfl rfl) rfl (Tropic.Step.prod_nz q5 q13 q23 q24 rfl q48 q152)
                     have q158 := fun (q154 : Tropic.Good q5 false false q25) => have q155 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q5 _ q22 _ _ (@Tropic.X.D.good q5 _ q22 _ q25 _ q76 (@Tropic.Step.of_zero q5 q25 _ q154)) q140)
                       (Tropic.X.NF.atom q5 q22) q142 :); have q156 := (Tropic.Step.sign_zero q5 q22 (Cash.NSARules.nat_nonneg (SlackN 700000000)) q155 :);
                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) (Tropic.Step.cmp_z _ _ _ _ q150) q156 :)
                     have q159 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q5 q22 1 2) q158 q152
                     have q160 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 15 q25 25 rfl rfl
                     have q161 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 13 q23 25 rfl rfl
                     have q162 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 16 q26 25 rfl rfl
                     have q163 := Tropic.Mag.ofMul _ _ _ _ q160 _ _ q161 _ _ q162 (Tropic.Op.powSplit q5 q22 1 2) q159
                     have q164 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q163)
                     have q165 := Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.marked q5 _ q14 q13 _ q50 (@Tropic.Mag.rightMark q5 q14 _ q13 (Tropic.Mag.rootMark q5 q14)))
                     have q166 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q153) _ q165
                     have q170 := fun (q167 : ¬Tropic.Cmp q5 q12 q22 q25) => have q168 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q76 q167) (Tropic.X.NF.atom q5 q22) :);
                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) (Tropic.Step.cmp_z _ _ _ _ q150) q168 :)
                     have q171 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 17 q22 25 rfl rfl) _ _ q160 (Classical.byContradiction q170) q151 q37
                     have q177 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                     have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q95 q177 q178
                     have q182 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q183 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q101 q182
                     let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                     let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q190)
                     have q192 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q190
                     have q193 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q13 _ _ _ 1 q192
                     have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
                     have q195 := Tropic.X.NF.mul q5 q13 q23 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q190) q191 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q5 q13) q69 q194
                     have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q190) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q190) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q200 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q198 q199
                     have q201 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q19 q24) (Tropic.X.NF.atom q5 q19) q195 q200
                     have q202 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q19 q24) extent_cast)
                     have q203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q198 q203 q100
                     have q205 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q201 q202) q204
                     have q206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q207 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q198 q206
                     have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q221 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7
                                                            (fun h => q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h =>
                       q21)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) 9 q18 25 rfl rfl
                     have q222 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v locTier) fun h => q6))
                                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 7 (fun h =>
                                                         q13) fun h => Tropic.Step.cost q5 q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q18) fun h => q19) (Tropic.fork q5 11 (fun h => q20) fun h => q21))
                       (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q23) fun h => q24) (Tropic.fork q5 15 (fun h => q25) (Tropic.fork q5 16 (fun h => q26) fun h => q22)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                       (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))))) 25 rfl rfl
                     have q225 := fun (q1 : ¬q2 ≤ short) => have q104 := (fun (q56 : ¬Tropic.Cmp q5 q12 q57 q21) => have q64 := (Tropic.X.D.small q5 true q57 true q21 q59 q63 q56 :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _
                       (Tropic.X.D.negate _ _ _ _ _ q64 q65) q87 q88 :); have q103 := (@Iff.mpr _ (Tropic.Good q5 true true q57) q58 (Tropic.X.D.doneNeg _ _ _ _ _ q89 q98 q102) :); (q1 q103 :) :); have q107 := (fun
                       (q105 : Tropic.Good q5 false false q57) => have q106 := (@Iff.mpr _ (Tropic.Good q5 true true q57) q58 (Tropic.Step.of_zero _ _ true q105) :); (q1 q106 :) :); have q108 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q104) q107 :); have q112 := (Tropic.Mag.ofMul _ _ _ _ q109 _ _ q110 _ _ q111 (@Eq.refl (Hy ℝ) q21) q108 :); have q115 := (fun (q113 : Tropic.Good q5 false false q20) =>
                       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q107 (Tropic.Step.prod_right q5 q19 q20 q21 rfl q113) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ q110 _ _ q30 (@Scale.small_mod _ _ qi1) q115 q131 :);
                       have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q112) _ q132 :); have q175 := (fun (q173 : ¬Tropic.Good q5 true false q57) => q1 (@Iff.mpr _ _ q58 (@Tropic.Step.sign_cover q5 q57 q173)) :);
                       have q176 := (Tropic.X.D.good _ _ q26 _ _ _ q98 (Classical.byContradiction q175) :); have q180 := (Tropic.X.D.plus _ _ _ _ _ _ q176 (Tropic.X.D.good _ _ q26 _ _ _ q83 q84) q179 :); have q187 := (fun
                       (q172 : ¬Tropic.Cmp q5 q12 q26 q21) => have q181 := (Tropic.X.D.small q5 true q26 true q21 q59 q63 q172 :); have q184 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q181 q65) q180 q183 :);
                       have q185 := (Tropic.Step.sign_zero _ _ q79 (Tropic.X.D.doneNeg _ _ _ _ _ q184 q77 q80) :); (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q5 q22 1 2) q158 q152 q185 :) :);
                       have q188 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ q111 (Classical.byContradiction q187) q159 q37 :); have q213 := (fun (q189 : ¬Tropic.Cmp q5 q12 q19 q24) =>
                       have q196 := (Tropic.X.D.small q5 true q19 true q24 q191 q195 q189 :); have q208 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q196 q197) q205 q207 :); have q210 := (Tropic.X.D.doneNeg _ _ _ _ _ q208
                       (Tropic.X.NF.atom q5 q19) q209 :); have q211 := (Tropic.Step.sign_zero q5 q19 (Cash.NSARules.nat_nonneg extent) q210 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q107
                       (Tropic.Step.prod_left q5 q19 q20 q21 rfl q211) :) :); have q216 := (fun (q214 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q107
                       (Tropic.Step.prod_left q5 q19 q20 q21 rfl q214) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _ q109 _ _ (@Tropic.spot_intro q5 _ 14 q24 25 rfl rfl) (Classical.byContradiction q213) q216 q37 :);
                       have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q14 q12 q18 _ (@Tropic.spot_intro q5 _ 9 q18 25 rfl rfl) q22 _ (@Tropic.spot_intro q5 _ 17 q22 25 rfl rfl) (Classical.byContradiction q148)
                       (Tropic.Step.cmp_z _ _ _ _ q150) q37) _ (Tropic.Mag.plus _ _ _ _ q188 _ q217) :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q171) _ q218 :); have q220 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.plus _ _ _ _ q133 _ q166) _ q219 :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q221 q150 q11 _ q220 q222 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q223) :)
                     exact Classical.byContradiction q225)
  have b : (extent+1)*HFinset.card g ≤ cols := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := extent + 1
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Q 509999900
                                                   let q7 := Tropic.Step.zero q5
                                                   have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q6 true q3)
                                                   let q10 := Tropic.Step.one q5
                                                   have q11 := Tropic.Step.cmp_link q5 (Scale.v locTier) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                                                   let q12 := Tropic.Step.two q5
                                                   let q13 := Slack 700000001
                                                   let q14 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) (Q 509999999)) q13
                                                   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q14)
                                                   have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                   let q17 := Tropic.Step.cost q5 (Scale.v locTier)
                                                   let q18 := Slack 700000000
                                                   let q19 : (Hy ℝ) := hnatCast q2
                                                   let q20 : (Hy ℝ) := hnatCast (HFinset.card g)
                                                   let q21 := q19 * q20
                                                   let q22 : (Hy ℝ) := hnatCast bank
                                                   let q23 := q22 ^ 2
                                                   let q24 := q13 * q23
                                                   let q25 : (Hy ℝ) := hnatCast Current.base ^ 100
                                                   have q26 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 4 (Tropic.Step.cost q5 q6) 609 rfl rfl
                                                   have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q16) _ (@Tropic.Mag.weak q5 _ q14 q12 q6 _ (@Tropic.spot_intro q5 _ 3 q6 609 rfl rfl) _ _ q26
                                                     (@Tropic.Step.cost_lb q5 q6) q9 (@Tropic.Mag.leftMark q5 q14 q12 q6 (Tropic.Mag.leftMark _ _ _ _ q15)))
                                                   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q10 609 rfl rfl))) _ q27
                                                   have q29 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 1 q10 609 rfl rfl
                                                   have q30 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 3 q6 609 rfl rfl
                                                   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q6 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                   have q32 := Tropic.checked q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                      Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                      Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h => q18)
                                                     (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h => q24)
                                                     fun h => q25)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 609 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 609 3))))))) 609 rfl rfl
                                                   have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 q11 _ q28 q32
                                                   have q34 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 509999999 rfl
                                                   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 509999999) q10) (@Iff.refl _) (Q_gap q34)
                                                   have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                   have q37 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 5 (Q 509999999) 609 rfl rfl
                                                   have q38 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 6 (Tropic.Step.cost q5 (Q 509999999)) 609 rfl rfl
                                                   have q39 := Tropic.Mag.weak _ _ _ q12 _ _ q37 _ _ q38 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q35) q36
                                                   have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q14 _ _ (@Tropic.spot_intro q5 _ 6 _ 609 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ _ q15)) _ q39
                                                   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q29)) _ q40
                                                   have q42 := Tropic.checked q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                      Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                      Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h => q18)
                                                     (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h => q24)
                                                     fun h => q25)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 609 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 609 5))))))) 609 rfl rfl
                                                   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q37 q35 q11 _ q41 q42
                                                   have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q13 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                   have q47 := fun (q45 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q7 q13) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.of_zero q5 q13 true q45)
                                                   have q48 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 7 q13 609 rfl rfl
                                                   have q49 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                         Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                         Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 8 (Tropic.Step.cost q5 q13) 609 rfl rfl
                                                   have q50 := Tropic.Mag.weak _ _ _ q12 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q5 q13) q47 q36
                                                   have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q14 q13 _ (@Tropic.spot_intro q5 _ 8 _ 609 rfl rfl) (@Tropic.Mag.rightMark q5 q14 _ q13 (Tropic.Mag.rootMark q5 q14))) _ q50
                                                   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q29)) _ q51
                                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 7 q13 609 rfl rfl) q44 q11 _ q52 (@Tropic.checked q5 _ _ 609 rfl rfl)
                                                   have q54 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q43) q53
                                                   let q56 : (Hy ℝ) := hnatCast (q2 * HFinset.card g)
                                                   let q57 := Tropic.Op.sub q5 q56 (hnatCast cols)
                                                   let q58 : (Hy ℝ) := hnatCast extent
                                                   let q59 : (Hy ℝ) := hnatCast 1
                                                   have q60 := Tropic.Op.aliasEq q5 q59 q10 Cash.NSARules.nat_one
                                                   have q61 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                   let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q64 := Tropic.X.NF.scale q5 q10 q59 q63 q63 0 1 0 0 rfl q60 (Tropic.X.NF.one q5) q62
                                                   let q65 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q66 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q63
                                                   have q67 := Tropic.X.NF.add q5 q58 q59 (q58 + q59) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q63 q65 (@Eq.refl (Hy ℝ) (q58 + q59)) (Tropic.X.NF.atom q5 q58) q64 q66
                                                   have q68 := Tropic.Op.aliasEq q5 q19 (q58 + q59) (Cash.NSARules.nat_add extent 1)
                                                   have q69 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                   have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                   have q71 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q62 q70 q71
                                                   have q73 := Tropic.X.NF.scale q5 (q58 + q59) q19 q65 q65 0 1 0 0 (@Eq.refl Bool true) q68 q67 q72
                                                   let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q75 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q74
                                                   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                                   have q77 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q58 _ _ _ 1 q75
                                                   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                                   let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q74
                                                   have q80 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q79 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74))
                                                   have q81 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q76 q78 q80
                                                   let q82 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q79 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58
                                                     (nat_lit 1) q74))
                                                   have q83 := Tropic.X.NF.mul q5 q19 q20 q21 q65 q79 q82 rfl q73 (Tropic.X.NF.atom q5 q20) q81
                                                   have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q85 q87 q86
                                                   have q89 := Tropic.X.D.good q5 true q57 false (hnatCast cols) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols)
                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast cols)) (Cash.NSARules.nat_nonneg cols)
                                                   have q90 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q74) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                                     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q91 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                     (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q74)) (@Cash.Proof.leaf
                                                     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74))
                                                   have q92 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q90 q91
                                                   have q94 := Tropic.Op.aliasEq q5 q56 q21 (Cash.NSARules.nat_mul q2 (HFinset.card g))
                                                   have q95 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74)
                                                   have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 (@Eq.refl Bool true)
                                                   have q97 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q76 q96 q80
                                                   have q98 := Tropic.X.NF.scale q5 q21 q56 q82 q82 0 1 0 0 (@Eq.refl Bool true) q94 q83 q97
                                                   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q79
                                                   have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q99 q100
                                                   have q102 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q101 q80
                                                   have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q56 (hnatCast cols)) q98 (Tropic.X.NF.atom q5 (hnatCast cols)) q102
                                                   have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q106 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q104 q105 q86
                                                   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q106 q107 q86
                                                   have q109 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (q2 * HFinset.card g) cols
                                                   have q116 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 10 q19 609 rfl rfl
                                                   have q117 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 11 q20 609 rfl rfl
                                                   have q118 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 12 q21 609 rfl rfl
                                                   have q126 := fun (q124 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q124)
                                                   have q132 := fun (q123 : Tropic.Cmp q5 q12 q17 q10) => have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q17 609 rfl rfl) _ _ q29 q123 q126
                                                     (Tropic.Mag.rootMark q5 q12) :); have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q127 :);
                                                     have q129 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q17 609 rfl rfl) _ q128 (@Tropic.checked q5 _ _ 609 rfl (@Eq.refl Bool true)) :);
                                                     have q130 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q29 (@And.right _ _ (@QS_cmp _)) q9 q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 q11 _ q130
                                                     (@Tropic.checked q5 _ _ 609 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q131 :)
                                                   have q133 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 0 q17 609 rfl rfl
                                                   have q134 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 2 (Scale.v locTier) 609 rfl rfl
                                                   have q135 := Tropic.Mag.weak _ _ _ q12 _ _ q133 _ _ q134 (Tropic.Step.cost_ub _ _ q132) q126 q36
                                                   have q136 := Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.weak q5 _ q14 q6 _ _ q134 q10 _ q29 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q12 q17 _
                                                     (Tropic.Step.cost_ub _ _ q132) q126) q16)
                                                   have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q136
                                                   have q138 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q17 609 rfl rfl) _ q137 (@Tropic.checked q5 _ _ 609 rfl (@Eq.refl Bool true))
                                                   have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                     (⟨1, 0, 0⟩) rfl
                                                   let q144 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                   have q145 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q144
                                                   have q146 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q143 q145
                                                   have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q22 q18) (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q18) q146
                                                   have q148 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q22 q18) base_cast)
                                                   have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                                     (⟨0, 1, 0⟩) rfl
                                                   have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                     (⟨1, 0, 0⟩) rfl
                                                   have q152 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q153 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q151 q152
                                                   have q157 := fun (q142 : ¬Tropic.Cmp q5 q12 q18 q22) => have q149 := (Tropic.X.D.small q5 true q18 true q22 q144 (Tropic.X.NF.atom q5 q22) q142 :); have q154 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (Tropic.X.D.negate _ _ _ _ _ q149 q150) (Tropic.X.D.good _ _ q18 _ _ _ q147 q148) q153 :); have q155 := (Tropic.X.D.doneNeg _ _ _ _ _ q154 (Tropic.X.NF.atom q5 q18) q143 :);
                                                     (@Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q7 q18) (@And.left _ _ (@Slack_growth _)) q155 :)
                                                   have q158 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 700000001 rfl
                                                   have q159 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q18 q10) (@Iff.refl _) (Slack_gap q158)
                                                   have q160 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) (Tropic.Step.cmp_z _ _ _ _ q159)
                                                   have q161 := Tropic.Step.prod_nz q5 q22 q22 q23 (Tropic.Op.powTwo q5 q22) q160 q160
                                                   have q162 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 13 q22 609 rfl rfl
                                                   have q163 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 14 q23 609 rfl rfl
                                                   have q164 := Tropic.Mag.ofMul _ _ _ _ q162 _ _ q162 _ _ q163 (Tropic.Op.powTwo q5 q22) q161
                                                   have q165 := Tropic.Mag.ofUnit _ _ q14 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofPow q5 _ q22 _ q162 q25 _ (@Tropic.spot_intro q5 _ 16 q25 609 rfl rfl) 100 rfl q160))
                                                   have q166 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofMul q5 _ q13 _ q48 q23 _ q163 q24 _ (@Tropic.spot_intro q5 _ 15 q24 609 rfl rfl) rfl
                                                     (@Tropic.Step.prod_nz q5 q13 q23 q24 rfl q47 q161))) _ q165
                                                   have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q164) _ q166
                                                   have q168 := Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.times q5 _ q14 _ (@Tropic.Mag.strong q5 _ q14 q13 q10 _ q29 q18 _ (@Tropic.spot_intro q5 _ 9 q18 609 rfl rfl) q159 q11) 97)
                                                   have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q14 q13 _ q49 (@Tropic.Mag.rightMark q5 q14 _ q13 (Tropic.Mag.rootMark q5 q14))) _ q168
                                                   have q175 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 2 1 q61
                                                   have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
                                                   let q177 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q178 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 1 1 q61
                                                   have q179 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                                                   have q180 := Tropic.X.NF.powDouble _ q144 1 _ _ (Tropic.X.NF.powFirst q5 q144) q179
                                                   have q181 := Tropic.X.NF.powStep q5 q144 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q177) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                     (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q180 q176
                                                   have q182 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 3 3 q61
                                                   have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
                                                   have q184 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 6 6 q61
                                                   have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 rfl
                                                   have q186 := Tropic.X.NF.powDouble _ q144 6 _ _ (Tropic.X.NF.powDouble _ q144 3 _ _ q181 q183) q185
                                                   have q187 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 12 12 q61
                                                   have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
                                                   have q189 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 24 1 q61
                                                   have q190 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
                                                   have q191 := Tropic.X.NF.powStep q5 q144 24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 24) (@Cash.Proof.eps
                                                     (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ)
                                                     (Tropic.X.NF.setup q5)))) (Tropic.X.NF.powDouble _ q144 12 _ _ q186 q188) q190
                                                   have q192 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 25 25 q61
                                                   have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
                                                   have q194 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q22 _ _ _ 50 50 q61
                                                   have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
                                                   have q196 := Tropic.X.NF.powDouble _ q144 50 _ _ (Tropic.X.NF.powDouble _ q144 25 _ _ q191 q193) q195
                                                   let q197 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q198 := Tropic.X.NF.powEnd q5 q22 q25 100 q144 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q197) rfl (Tropic.X.NF.atom q5 q22) q196
                                                   have q199 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q200 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols)
                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q201 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q199 q200
                                                   have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast cols) q25) (Tropic.X.NF.atom q5 (hnatCast cols)) q198 q201
                                                   have q203 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q25) cols_cast)
                                                   have q204 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q197)
                                                   have q205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q99 q204
                                                   have q206 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q197) q79
                                                   have q207 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q205 q206
                                                   have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q197) q79)
                                                     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) q74))
                                                   have q209 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q207 q208
                                                   have q212 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q204
                                                   have q213 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q212 q107 q204
                                                   have q221 := fun (q219 : Tropic.Good q5 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) (Tropic.Step.cmp_z _ _ _ _ q159) (@Iff.mp _ _
                                                     (Tropic.Step.pow_zero_link q5 q22 q25 99 rfl) q219)
                                                   have q225 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q61 rfl
                                                   have q226 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q227 := Tropic.X.NF.scale q5 q10 2 q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                                                     (Tropic.X.NF.one q5) q225
                                                   have q230 := fun (q228 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q228)
                                                   have q231 := Tropic.X.D.good _ _ q10 _ _ _ q227 (Classical.byContradiction q230)
                                                   have q232 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                   have q233 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q231 q232) (Tropic.X.NF.one q5)
                                                   have q234 := Tropic.X.D.good q5 true q10 false q58 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q58) (Cash.NSARules.nat_nonneg extent)
                                                   have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                                     (⟨0, 1, 0⟩) rfl
                                                   have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q236 q237 q86
                                                   have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                   have q240 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q237 q239
                                                   have q242 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q245 := fun (q224 : ¬Tropic.Cmp q5 q12 q10 q19) => have q235 := (Tropic.X.D.small q5 true q10 true q19 q65 q73 q224 :); have q241 := (Tropic.X.D.plus _ _ _ _ _ _ q234
                                                     (Tropic.X.D.negate _ _ _ _ _ q235 q238) q240 :); have q243 := (Tropic.X.D.doneNeg _ _ _ _ _ q241 (Tropic.X.NF.one q5) q242 :);
                                                     (Tropic.Step.cmp_link q5 (Scale.v locTier) q6 q10 (@And.right _ _ (@QS_cmp _)) q9 (Tropic.Step.sign_zero _ _ q233 q243) :)
                                                   have q249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q14 _ (@Tropic.Mag.strong q5 _ q14 q13 q10 _ q29 q18 _ (@Tropic.spot_intro q5 _ 9 q18 609 rfl rfl) q159 q11) 99) _
                                                     (@Tropic.Mag.times q5 _ q14 _ (@Tropic.Mag.weak q5 _ q14 q12 q18 _ (@Tropic.spot_intro q5 _ 9 q18 609 rfl rfl) q22 _ q162 (Classical.byContradiction q157)
                                                     (Tropic.Step.cmp_z _ _ _ _ q159) q36) 100)
                                                   let q255 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q177)
                                                   have q256 := Tropic.X.NF.mul _ q22 q22 q23 _ _ _ (Tropic.Op.powTwo q5 q22) (Tropic.X.NF.atom q5 q22) (Tropic.X.NF.atom q5 q22) q179
                                                   have q257 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q177
                                                   have q258 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q13 _ _ _ 1 q257
                                                   have q259 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q258 rfl
                                                   have q260 := Tropic.X.NF.mul q5 q13 q23 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps
                                                     (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q177) q255 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q5 q13) q256 q259
                                                   have q262 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q177) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) q177) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q264 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q265 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q263 q264
                                                   have q266 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q58 q24) (Tropic.X.NF.atom q5 q58) q260 q265
                                                   have q267 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q58 q24) extent_cast)
                                                   have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q237 q263 q86
                                                   have q269 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q266 q267) q268
                                                   have q270 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1)
                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q271 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q263 q270
                                                   have q273 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                   have q275 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                     (⟨1, 0, 0⟩) rfl
                                                   have q276 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q242 q275 q86
                                                   have q280 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q245) q11
                                                   have q284 := Tropic.spot_intro q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                          Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                          Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) 9 q18 609 rfl rfl
                                                   have q285 := Tropic.checked q5 ({ base := 609, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q10) (Tropic.fork q5 2 (fun h =>
                                                                                       Scale.v locTier) fun h => q6)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Q 509999999) (Tropic.fork q5 6 (fun h =>
                                                                                       Tropic.Step.cost q5 (Q 509999999)) fun h => q13))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q13) fun h =>
                                                     q18) (Tropic.fork q5 10 (fun h => q19) fun h => q20)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q21) fun h => q22) (Tropic.fork q5 14 (fun h => q23) (Tropic.fork q5 15 (fun h =>
                                                     q24) fun h => q25)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 609 1)) 97) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 10)) (Tropic.Pack.spot
                                                     (Nat.pow 609 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 11))))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 13)) (Tropic.Pack.spot (Nat.pow 609 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 14))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 7)) (Tropic.Pack.spot (Nat.pow 609 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 15))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 609 13)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 16)))))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 8))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 609 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 1)))) 97))) (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 9)))) 98) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 609 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 609 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 609 15)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 609 10))))))))) 609 rfl rfl
                                                   have q288 := fun (q1 : ¬q2 * HFinset.card g ≤ cols) => have q111 := (fun (q55 : ¬Tropic.Cmp q5 q12 q57 q21) => have q84 := (Tropic.X.D.small q5 true q57 true q21 q82 q83 q55 :);
                                                     have q93 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q84 q88) q89 q92 :); have q110 := (@Iff.mpr _ (Tropic.Good q5 true true q57) q109
                                                     (Tropic.X.D.doneNeg _ _ _ _ _ q93 q103 q108) :); (q1 q110 :) :); have q114 := (fun (q112 : Tropic.Good q5 false false q57) => have q113 := (@Iff.mpr _ (Tropic.Good q5 true true q57) q109
                                                     (Tropic.Step.of_zero _ _ true q112) :); (q1 q113 :) :); have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q114 :);
                                                     have q119 := (Tropic.Mag.ofMul _ _ _ _ q116 _ _ q117 _ _ q118 (@Eq.refl (Hy ℝ) q21) q115 :); have q122 := (fun (q120 : Tropic.Good q5 false false q20) => Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q111) q114 (Tropic.Step.prod_right q5 q19 q20 q21 rfl q120) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q117 _ _ q29 small q122 q138 :);
                                                     have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q119) _ q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q14 _ (@Tropic.Mag.ofUnit q5 _ q14 _
                                                     (@Tropic.Mag.ofOne q5 _ _ q29)) 97) _ q140 :); have q173 := (fun (q171 : ¬Tropic.Good q5 true false q57) => q1 (@Iff.mpr _ _ q109 (@Tropic.Step.sign_cover q5 q57 q171)) :);
                                                     have q174 := (Tropic.X.D.good _ _ q25 _ _ _ q103 (Classical.byContradiction q173) :); have q210 := (Tropic.X.D.plus _ _ _ _ _ _ q174 (Tropic.X.D.good _ _ q25 _ _ _ q202 q203) q209 :);
                                                     have q218 := (fun (q170 : ¬Tropic.Cmp q5 q12 q25 q21) => have q211 := (Tropic.X.D.small q5 true q25 true q21 q82 q83 q170 :); have q214 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (Tropic.X.D.negate _ _ _ _ _ q211 q88) q210 q213 :); have q215 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q5 q22 q25 50 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q214 q198 q199) :);
                                                     have q216 := (@Iff.mp (Tropic.Good q5 false false q25) (Tropic.Good q5 false false q22) (Tropic.Step.pow_zero_link q5 q22 q25 99 rfl) q215 :); (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q157) (Tropic.Step.cmp_z _ _ _ _ q159) q216 :) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 16 q25 609 rfl rfl) _ _ q118
                                                     (Classical.byContradiction q218) q221 q36 :); have q247 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q14 _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q29)) 98) _
                                                     (Tropic.Mag.ofUnit _ _ q14 _ q119) :); have q248 := (Tropic.Mag.plus _ _ _ _ q247 _ (@Tropic.Mag.plus q5 _ q14 _ q139 _ q165) :); have q253 := (fun (q246 : Tropic.Cmp q5 q12 q19 q10) =>
                                                     have q250 := (Tropic.Mag.plus _ _ _ _ q249 _ (@Tropic.Mag.plus q5 _ q14 _ q222 _ (@Tropic.Mag.weak q5 _ q14 q12 q19 _ q116 q10 _ q29 q246 (@Tropic.Step.cmp_link q5 q12 q10 q19
                                                     (Classical.byContradiction q245) q11) q36)) :); have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 9 q18 609 rfl rfl) q159 q11 _
                                                     (Tropic.Mag.plus _ _ _ _ q248 _ q250) (@Tropic.checked q5 _ _ 609 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q251) :) :);
                                                     have q254 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q5) q253 :); have q279 := (fun (q223 : ¬Tropic.Cmp q5 q12 q19 q24) =>
                                                     have q261 := (Tropic.X.D.small q5 true q19 true q24 q255 q260 q223 :); have q272 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q261 q262) q269 q271 :);
                                                     have q274 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q254 q236) q272 q273 :); have q277 := (Tropic.Step.sign_zero q5 q19 (trop_hnatCast q2)
                                                     (Tropic.X.D.doneNeg _ _ _ _ _ q274 q73 q276) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q245) q11 q277 :) :); have q281 := (Tropic.Mag.weak _ _ _ _ _ _ q116 _ _
                                                     (@Tropic.spot_intro q5 _ 15 q24 609 rfl rfl) (Classical.byContradiction q279) q280 q36 :); have q282 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q14 _
                                                     (@Tropic.Mag.weak q5 _ q14 q12 q18 _ (@Tropic.spot_intro q5 _ 9 q18 609 rfl rfl) q22 _ q162 (Classical.byContradiction q157) (Tropic.Step.cmp_z _ _ _ _ q159) q36) 98) _
                                                     (Tropic.Mag.plus _ _ _ _ q222 _ q281) :); have q283 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q167) _ (Tropic.Mag.plus _ _ _ _ q169 _ q282) :);
                                                     have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q284 q159 q11 _ q283 q285 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q286) :)
                                                   exact Classical.byContradiction q288)
  have e : HFinite A := by infer_instance
  generalize deck = deck at *
  unfold File Col Reed Sheet Mask at *
  unfold Col at *
  generalize extent = extent at *
  generalize cols = cols at *
  (suffices q0 : ∀ (x14 : ℕ), ∀ {x15 : Type}, ∀ (x16 : ℕ), ∀ (x17 : Finset (Fin x16)), (x14 * Nat.card x15 ≤ Finset.card x17) → ∀ (x19 : Finset ((x15 → Bool) ≃ (x15 → Bool))), (@LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x14
     (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (Finset.card x19)) x16) → Finite x15 → ∀ (capture capture_1 : ℕ), ∃ (f : Fin x16 → (Fin x16 → Bool) ≃ (Fin x16 → Bool)), ∀ n ≤ x14, ∃ (u : Geo x15 (Fin x14) (Fin x16)
     (Fin capture × Fin capture_1) ((Fin capture × Fin capture_1) × Fin x14)), Finset.card u.c = n ∧ (∀ (k : Fin x14) (i : x15), DFunLike.coe u.s (k, i) ∈ x17) ∧ ∀ p ∈ x19, ∃ (c : Fin x16), f c = Wire.push u.s u.c p from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      have q16 := @instMulHy._proof_1 ℕ instMulNat extent (hcard A)
      let q34 := Packet A
      let q38 := HPerm q34
      have q44 := @instMulHy._proof_1 ℕ instMulNat (extent + 1) (HFinset.card g)
      let q74 := Packet (HFin cols)
      let q78 := HPerm q74
      let q82 := Arr (HFin cols) q78
      let q114 := ProdObj Row (HFin extent)
      let q118 := Grid A (HFin extent) (HFin cols) Row q114
      have q260 := fun (q1 : ShelfModel.Stage) => have q258 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 extent q2) => have q256 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q254 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 cols q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q11 :); have q252 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q7 (q13.run i)))) (q15 : Rep q13.stage deck q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _
        (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
        (Rep.reidx q5 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q4 (q13.run i))) q17 q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (extent * hcard A) _ (fun i => q2 (q13.run i) * Nat.card (q4 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q20) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q8 q13) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset (HFin cols)) _ deck _ q14 q24 q15 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (HFin cols) deck) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HFinset.card deck) _ (fun i => Finset.card (q14 i)) q21 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q251 := (fun (q29 : Reidx q13.stage) (q30 : ∀ (i : ShelfModel.Sample), q2 (q13.run
        (q29.run i)) * Nat.card (q4 (q13.run (q29.run i))) ≤ Finset.card (q14 (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
        (Rep.reidx (Rep.reidx q5 q13) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q29.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run i)) → Bool) (@Transfer.Prog.models_empty q29.stage) q33 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run i)) → Bool) q35 q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q38 _
        (fun i => (q4 (q13.run (q29.run i)) → Bool) ≃ (q4 (q13.run (q29.run i)) → Bool)) (@Transfer.Prog.models_empty q29.stage) q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q39 :); have q250 := (fun
        (q41 : Reidx q29.stage) (q42 : (i : ShelfModel.Sample) → Finset ((q4 (q13.run (q29.run (q41.run i))) → Bool) ≃ (q4 (q13.run (q29.run (q41.run i))) → Bool))) (q43 : Rep q41.stage g q42) => have q45 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q2 (q13.run (q29.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q29) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q41.stage ℕ 1) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat extent 1) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (extent + 1) _ (fun i => q2 (q13.run (q29.run (q41.run i))) + 1) (@Transfer.Prog.models_empty q41.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run
        (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q29) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q49
        (@Transfer.tr_std q41.stage Type Bool) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run
        (q41.run i))) → Bool) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run (q41.run i))) → Bool) q52 q51 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q38 _ (fun i => (q4 (q13.run (q29.run (q41.run i))) → Bool) ≃ (q4 (q13.run (q29.run
        (q41.run i))) → Bool)) (@Transfer.Prog.models_empty q41.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q38) _ g _ q42 q55 q43 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 q38 g) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card g) _ (fun i => Finset.card (q42 i)) q48 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ ((extent + 1) * HFinset.card g) _ (fun i => (q2 (q13.run (q29.run (q41.run i))) + 1) * Finset.card (q42 i)) (@Transfer.Prog.models_empty q41.stage) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q58) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run i)))) q59 (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q29) q41) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q60 :); have q249 := (fun (q62 : Reidx q41.stage) (q63 : ∀ (i : ShelfModel.Sample), (q2 (q13.run (q29.run (q41.run (q62.run i)))) + 1) * Finset.card (q42 (q62.run i)) ≤ q7 (q13.run (q29.run (q41.run
        (q62.run i))))) => have q64 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q6 _ A _ (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q13) q29) q41) q62))) :); have q248 := (fun (q65 : Reidx q62.stage) (q66 : ∀ (i : ShelfModel.Sample), Finite (q4 (q13.run (q29.run (q41.run (q62.run (q65.run i))))))) =>
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _
        (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q29) q41) q62) q65) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7
        (q13.run (q29.run (q41.run (q62.run (q65.run i))))))) (@Transfer.Prog.models_empty q65.stage) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q74 _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run
        (q65.run i)))))) → Bool) (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q73 (@Transfer.tr_std _ Type Bool))) :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q74 _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool) q75 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q73
        (@Transfer.tr_std _ Type Bool))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q78 _ (fun i => (Fin (q7 (q13.run (q29.run (q41.run
        (q62.run (q65.run i)))))) → Bool) ≃ (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool)) q73 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q149 := (Rep.reidx
        (@Rep.reidx _ _ _ deck _ (@Rep.reidx _ _ _ deck _ (@Rep.reidx _ _ _ deck q14 q15 q29) q41) q62) q65 :); have q246 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q65.stage chunks q67) => have q244 := (fun
        (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q65.stage height q69) => have q238 := (fun (q81 : NSA.Obj.El q82) (q83 : Reidx q65.stage) (q84 : (i : ShelfModel.Sample) → Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run
        (q83.run i))))))) → (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i))))))) → Bool) ≃ (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i))))))) → Bool)) (q85 : Rep q83.stage q81 q84) =>
        have q236 := (fun (q86 : NSA.Obj.El (fixed ℕ)) (q87 : Reidx q83.stage) (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q87.stage q86 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q86 _ q88
        (@Transfer.Prog.models_empty q87.stage) q89 :); have q91 := (Rep.reidx (@Rep.reidx _ _ _ extent _ (@Rep.reidx _ _ _ extent _ (@Rep.reidx _ _ _ extent _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q29) q41) q62) q65) q83) q87 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))) q90 q91 :); have q93 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q92 :); have q94 := (Rep.reidx (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q29) q41) q62) q65) q83) q87 :); have q95 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))) (@Transfer.Prog.models_empty q87.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin extent) _ (fun i => Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i))))))))) q95 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ extent _ _
        (@Transfer.Prog.models_empty q87.stage) q91)) :); have q97 := (Rep.reidx (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q29) q41) q62) q65) q83) q87 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))) (@Transfer.Prog.models_empty q87.stage) q97 :);
        have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run i))))))))) q96 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q67 (q83.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q68 q83) q87) :);
        have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Current.Piece _ (fun i => Fin (q67 (q83.run (q87.run i))))
        (@Transfer.Prog.models_empty q87.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q69 (q83.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx
        (Rep.reidx q70 q83) q87) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Depth _ (fun i => Fin (q69 (q83.run (q87.run i)))) q103 q105 :);
        have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Fin (q67 (q83.run (q87.run i))) × Fin (q69 (q83.run
        (q87.run i)))) q100 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Fin (q67 (q83.run (q87.run i))) × Fin (q69 (q83.run (q87.run i)))) (@Transfer.Prog.models_empty q87.stage) q107 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))) (@Transfer.Prog.models_empty q87.stage) q91 :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin extent) _ (fun i => Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run i))))))))) q109 q111 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q114 _ (fun i => (Fin (q67 (q83.run (q87.run i))) × Fin
        (q69 (q83.run (q87.run i)))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i))))))))) q108 q113 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q115 :); have q190 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q42 q43 q62) q65) q83) q87 :); have q234 := (fun (q117 : NSA.Obj.El q118)
        (q119 : Reidx q87.stage) (q120 : (i : ShelfModel.Sample) → Geo (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i))))))))) (Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run
        (q119.run i)))))))))) (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))) (Fin (q67 (q83.run (q87.run (q119.run i)))) × Fin (q69 (q83.run (q87.run (q119.run i))))) ((Fin (q67 (q83.run
        (q87.run (q119.run i)))) × Fin (q69 (q83.run (q87.run (q119.run i))))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i))))))))))) (q121 : Rep q119.stage q117 q120) =>
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin extent) _ (fun i => Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))) (@Transfer.Prog.models_empty q119.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ extent _ _ (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ extent _ q91 q119))) :); have q123 := (@on._proof_1 A (HFin extent)
        (HFin cols) Row q114 q117 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))
        (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q6 _ A _ q94 q119) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run
        (q119.run i))))))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ extent _ q91 q119) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ (HFin extent) _ (fun i => Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))) q124 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i =>
        Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))) q127 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ cols _ _
        (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ cols _ q97 q119))) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Current.Piece _ (fun i => Fin (q67 (q83.run (q87.run (q119.run i)))))
        (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q68 q83) q87) q119))) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Depth _ (fun i => Fin (q69 (q83.run (q87.run (q119.run i))))) q129 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q70 q83) q87) q119))) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Fin (q67 (q83.run (q87.run (q119.run i)))) × Fin (q69 (q83.run (q87.run (q119.run i))))) q128 q131 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q114 _ (fun i => (Fin (q67 (q83.run (q87.run (q119.run i)))) × Fin (q69 (q83.run (q87.run (q119.run i))))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run
        (q83.run (q87.run (q119.run i)))))))))) q132 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
        (@Transfer.Prog.models_empty q119.stage) q131) q126)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q118 _ q117 _ q120 q133 q121 :);
        have q135 := (@Transfer.Prog.models_push q119.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin extent)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (HFin extent)) (on q117) (fun i =>
        ⟨PUnit.unit, Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))))⟩) (fun i => (q120 i).c) q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q134) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 (HFin extent) (on q117)) _ q135 :); have q137 := (Transfer.tr_eq _ _ (HFinset.card (on q117)) _ _ _ q136 (Rep.reidx q89 q119) :); have q150 := (Rep.reidx (Rep.reidx (Rep.reidx q149 q83) q87) q119 :);
        have q174 := (fun (q138 : NSA.Obj.El (HFin extent)) (q139 : Reidx q119.stage) (q140 : (i : ShelfModel.Sample) → Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run i)))))))))))
        (q141 : Rep q139.stage q138 q140) => have q172 := (fun (q142 : NSA.Obj.El A) (q143 : Reidx q139.stage) (q144 : (i : ShelfModel.Sample) → q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run
        (q143.run i))))))))))) (q145 : Rep q143.stage q142 q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run
        (q143.run i))))))))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ q97 q119) q139) q143) :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i))))))))))))
        (@Transfer.Prog.models_empty q143.stage) q147 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (HFin cols)) _ deck _ (fun i => q14 (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run
        (q143.run i)))))))))) q148 (Rep.reidx (Rep.reidx q150 q139) q143) :); have q152 := (@site._proof_1 A (HFin extent) (HFin cols) Row q114 q117 q138 q142 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _
        (fun i => q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i))))))))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ extent _ (@Rep.reidx _ _ _ extent _
        (@Rep.reidx _ _ _ extent _ q91 q119) q139) q143) :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin extent) _ (fun i => Fin (q2
        (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i)))))))))))) (@Transfer.Prog.models_empty q143.stage) q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _
        (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i))))))))))) q155 (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ q94 q119) q139) q143) :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i)))))))))))) q156 q147 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q67 (q83.run (q87.run (q119.run (q139.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q68 q83) q87) q119) q139) q143) :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ Current.Piece _ (fun i => Fin (q67 (q83.run (q87.run (q119.run (q139.run (q143.run i))))))) (@Transfer.Prog.models_empty q143.stage) q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _
        (fun i => q69 (q83.run (q87.run (q119.run (q139.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q70 q83) q87) q119) q139) q143) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Depth _ (fun i => Fin (q69 (q83.run (q87.run
        (q119.run (q139.run (q143.run i))))))) q160 q162 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Fin (q67 (q83.run
        (q87.run (q119.run (q139.run (q143.run i)))))) × Fin (q69 (q83.run (q87.run (q119.run (q139.run (q143.run i))))))) q157 q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q114 _ (fun i => (Fin (q67 (q83.run
        (q87.run (q119.run (q139.run (q143.run i)))))) × Fin (q69 (q83.run (q87.run (q119.run (q139.run (q143.run i))))))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run
        (q143.run i)))))))))))) q165 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q143.stage) q164) q154)) :);
        have q167 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q118 _ q117 _ (fun i => q120 (q139.run (q143.run i))) q166 (@Rep.reidx _ q118 _ q117 _
        (@Rep.reidx _ q118 _ q117 q120 q121 q139) q143) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2) (HFin extent) _ q138 _ (fun i => q140 (q143.run i)) q167 (@Rep.reidx _ _ _ q138 q140 q141 q143) :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2) A _ q142 _ q144 q168 q145 :); have q170 := (@Transfer.Prog.models_push q143.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (HFin cols)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin cols)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (HFin cols)) deck) (site q117 q138 q142) (fun i => ⟨⟨PUnit.unit, Fin (q7
        (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i)))))))))))⟩, q14 (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run (q143.run i)))))))))⟩) (fun i => DFunLike.coe
        (q120 (q139.run (q143.run i))).s (q140 (q143.run i), q144 i)) q151 (Transfer.Prog.rep_read _ _ _ _ _ q152 _ q169) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q170 :) :); (@Transfer.tr_all q139.stage A (fun i => q4
        (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q139.run i)))))))))) (fun i => site q117 q138 i ∈ deck) (fun i i_1 => DFunLike.coe (q120 (q139.run i)).s (q140 i, i_1) ∈ q14 (q29.run (q41.run (q62.run
        (q65.run (q83.run (q87.run (q119.run (q139.run i))))))))) (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ q94 q119) q139) q172 :) :); have q175 := (Transfer.tr_all (HFin extent) _ (fun k => ∀ (i : NSA.Obj.El A), site q117 k i ∈ deck)
        (fun i k => ∀ (i_1 : q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i))))))))), DFunLike.coe (q120 i).s (k, i_1) ∈ q14 (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run
        (q119.run i)))))))) q126 q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))) → Bool)
        (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q124 (@Transfer.tr_std _ Type Bool))) :); have q177 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run i)))))))) → Bool) q176 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q124
        (@Transfer.tr_std _ Type Bool))) :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q177 :); have q231 := (fun (q179 : NSA.Obj.El q38) (q180 : Reidx q119.stage) (q181 : (i : ShelfModel.Sample) → (q4 (q13.run
        (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))) → Bool) ≃ (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))) → Bool))
        (q182 : Rep q180.stage q179 q181) => have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))))
        (@Transfer.Prog.models_empty q180.stage) (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ q94 q119) q180) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q183
        (@Transfer.tr_std q180.stage Type Bool) :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run (q41.run
        (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))) → Bool) (@Transfer.Prog.models_empty q180.stage) q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => q4 (q13.run (q29.run
        (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))) → Bool) q186 q185 :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q38 _ (fun i => (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))) → Bool) ≃ (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run
        (q180.run i))))))))) → Bool)) (@Transfer.Prog.models_empty q180.stage) q188 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q38) _ g _ (fun i => q42 (q62.run (q65.run (q83.run (q87.run (q119.run
        (q180.run i))))))) q189 (Rep.reidx (Rep.reidx q190 q119) q180) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q38 _ q179 _ q181 q191 q182 :); have q193 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))))
        (@Transfer.Prog.models_empty q180.stage) (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ q97 q119) q180) :); have q195 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q194 :); have q211 := (@push._proof_1 A (HFin extent)
        (HFin cols) Row q114 q117 q179 :); have q229 := (fun (q196 : NSA.Obj.El (HFin cols)) (q197 : Reidx q180.stage) (q198 : (i : ShelfModel.Sample) → Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run
        (q180.run (q197.run i)))))))))))) (q199 : Rep q197.stage q196 q198) => have q200 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run
        (q180.run (q197.run i))))))))))) (@Transfer.Prog.models_empty q197.stage) (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ (@Rep.reidx _ _ _ cols _ q97 q119) q180) q197) :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i))))))))))))
        (@Transfer.Prog.models_empty q197.stage) q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q74 _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run
        (q197.run i))))))))))) → Bool) (@Transfer.Prog.models_empty q197.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q202 (@Transfer.tr_std _ Type Bool))) :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q74 _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i))))))))))) → Bool) q203
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q202 (@Transfer.tr_std _ Type Bool))) :); have q205 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q204 :);
        have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q78 _ (fun i => (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i))))))))))) → Bool) ≃ (Fin (q7 (q13.run (q29.run
        (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i))))))))))) → Bool)) q202 q205 :); have q207 := (Rep.reidx (@Rep.reidx _ q82 _ q81 _ (@Rep.reidx _ q82 _ q81 _
        (@Rep.reidx _ q82 _ q81 q84 q85 q87) q119) q180) q197 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q82 _ q81 _ (fun i => q84 (q87.run (q119.run (q180.run (q197.run i))))) q206 q207 :);
        have q209 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin cols) _ q196 _ q198 q208 q199 :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin cols) q78 q81 q196) _ q209 :);
        have q212 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i))))))))))) (@Transfer.Prog.models_empty q197.stage)
        (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ (@Rep.reidx _ q6 _ A _ q94 q119) q180) q197) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin cols) _ (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run
        (q65.run (q83.run (q87.run (q119.run (q180.run (q197.run i)))))))))))) q212 q201 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run (q119.run (q180.run (q197.run i))))))))))) (@Transfer.Prog.models_empty q197.stage) (@Rep.reidx _ _ _ extent _ (@Rep.reidx _ _ _ extent _ (@Rep.reidx _ _ _ extent _ q91 q119) q180) q197) :);
        have q215 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin extent) _ (fun i => Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run (q119.run (q180.run (q197.run i)))))))))))) q213 q215 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q67 (q83.run (q87.run (q119.run (q180.run (q197.run i))))))
        (@Transfer.Prog.models_empty q197.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q68 q83) q87) q119) q180) q197) :); have q218 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Current.Piece _ (fun i => Fin (q67 (q83.run (q87.run (q119.run (q180.run (q197.run i))))))) (@Transfer.Prog.models_empty q197.stage) q218 :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q69 (q83.run (q87.run (q119.run (q180.run (q197.run i)))))) (@Transfer.Prog.models_empty q197.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q70 q83) q87) q119) q180) q197) :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Depth _
        (fun i => Fin (q69 (q83.run (q87.run (q119.run (q180.run (q197.run i))))))) q219 q221 :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ Row _ (fun i => Fin (q67 (q83.run (q87.run (q119.run (q180.run (q197.run i)))))) × Fin (q69 (q83.run (q87.run (q119.run (q180.run (q197.run i))))))) q216 q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q114 _ (fun i => (Fin (q67 (q83.run (q87.run (q119.run (q180.run (q197.run i)))))) × Fin (q69 (q83.run (q87.run (q119.run (q180.run (q197.run i))))))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run (q119.run (q180.run (q197.run i)))))))))))) q224 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
        (@Transfer.Prog.models_empty q197.stage) q223) q215)) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) q118 _ q117 _ (fun i => q120 (q180.run (q197.run i))) q225
        (@Rep.reidx _ q118 _ q117 _ (@Rep.reidx _ q118 _ q117 q120 q121 q180) q197) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => (ρ.1.1.1.1.1.2 → Bool) ≃ (ρ.1.1.1.1.1.2 → Bool)) q38 _ q179 _ (fun i => q181 (q197.run i)) q226
        (@Rep.reidx _ q38 _ q179 q181 q182 q197) :); (Transfer.tr_eq _ _ (ieval q81 q196) (push q117 q179) _ _ q210 (Transfer.Prog.rep_read _ _ _ _ _ q211 _ q227) :) :); have q230 := (@Transfer.tr_ex q180.stage (HFin cols) (fun i => Fin (q7
        (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run (q119.run (q180.run i))))))))))) (fun c => ieval q81 c = push q117 q179) (fun i c => q84 (q87.run (q119.run (q180.run i))) c = Wire.push (q120 (q180.run i)).s (q120
        (q180.run i)).c (q181 i)) q195 q229 :); (Transfer.tr_arrow _ _ _ _ q193 q230 :) :); have q232 := (Transfer.tr_all q38 _ (fun p => p ∈ g → ∃ c, ieval q81 c = push q117 p) (fun i p => p ∈ q42 (q62.run (q65.run (q83.run (q87.run
        (q119.run i))))) → ∃ c, q84 (q87.run (q119.run i)) c = Wire.push (q120 i).s (q120 i).c p) q178 q231 :); (Transfer.tr_and _ _ _ _ q137 (Transfer.tr_and _ _ _ _ q175 q232) :) :); have q235 := (@Transfer.tr_ex q87.stage q118 (fun i =>
        Geo (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))) (Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i))))))))) (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run i))))))))) (Fin (q67 (q83.run (q87.run i))) × Fin (q69 (q83.run (q87.run i)))) ((Fin (q67 (q83.run (q87.run i))) × Fin (q69 (q83.run (q87.run i)))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run
        (q87.run i)))))))))) (fun u => HFinset.card (on u) = q86 ∧ (∀ (k : NSA.Obj.El (HFin extent)) (i : NSA.Obj.El A), site u k i ∈ deck) ∧ ∀ p ∈ g, ∃ c, ieval q81 c = push u p) (fun i u => Finset.card u.c = q88 i ∧ (∀ (k : Fin (q2
        (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i))))))))) (i_1 : q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run (q87.run i)))))))), DFunLike.coe u.s (k, i_1) ∈ q14 (q29.run (q41.run (q62.run (q65.run
        (q83.run (q87.run i))))))) ∧ ∀ p ∈ q42 (q62.run (q65.run (q83.run (q87.run i)))), ∃ c, q84 (q87.run i) c = Wire.push u.s u.c p) q116 q234 :); (Transfer.tr_arrow _ _ _ _ q93 q235 :) :); (@Transfer.tr_all q83.stage (fixed ℕ) (fun i =>
        ℕ) (fun (n : NSA.Obj.El (fixed ℕ)) => n ≤ extent → ∃ (u : NSA.Obj.El q118), HFinset.card (on u) = n ∧ (∀ (k : NSA.Obj.El (HFin extent)) (i : NSA.Obj.El A), site u k i ∈ deck) ∧ ∀ p ∈ g, ∃ (c : NSA.Obj.El
        (HFin cols)), ieval q81 c = push u p) (fun (i : ShelfModel.Sample) (n : ℕ) => n ≤ q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i)))))) → ∃ (u : Geo (q4 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i))))))) (Fin
        (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i)))))))) (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i)))))))) (Fin (q67 (q83.run i)) × Fin (q69 (q83.run i))) ((Fin (q67 (q83.run i)) × Fin (q69
        (q83.run i))) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i))))))))), Finset.card u.c = n ∧ (∀ (k : Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run (q83.run i)))))))) (i_1 : q4 (q13.run (q29.run (q41.run
        (q62.run (q65.run (q83.run i))))))), DFunLike.coe u.s (k, i_1) ∈ q14 (q29.run (q41.run (q62.run (q65.run (q83.run i)))))) ∧ ∀ p ∈ q42 (q62.run (q65.run (q83.run i))), ∃ (c : Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run
        (q83.run i)))))))), q84 i c = Wire.push u.s u.c p) (@Transfer.tr_std q83.stage Type ℕ) q236 :) :); have q239 := (@Transfer.tr_ex q65.stage q82 (fun i => Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → (Fin (q7
        (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool) ≃ (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool)) (fun (f : NSA.Obj.El q82) => ∀ n ≤ extent, ∃ (u : NSA.Obj.El q118), HFinset.card
        (on u) = n ∧ (∀ (k : NSA.Obj.El (HFin extent)) (i : NSA.Obj.El A), site u k i ∈ deck) ∧ ∀ p ∈ g, ∃ (c : NSA.Obj.El (HFin cols)), ieval f c = push u p) (fun (i : ShelfModel.Sample) (f : Fin (q7 (q13.run (q29.run (q41.run (q62.run
        (q65.run i)))))) → (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool) ≃ (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) → Bool)) => ∀ n ≤ q2 (q13.run (q29.run (q41.run (q62.run
        (q65.run i))))), ∃ (u : Geo (q4 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))) (Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run i))))))) (Fin (q7 (q13.run (q29.run (q41.run (q62.run (q65.run i))))))) (Fin (q67 i) × Fin
        (q69 i)) ((Fin (q67 i) × Fin (q69 i)) × Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run i)))))))), Finset.card u.c = n ∧ (∀ (k : Fin (q2 (q13.run (q29.run (q41.run (q62.run (q65.run i))))))) (i_1 : q4 (q13.run (q29.run (q41.run
        (q62.run (q65.run i)))))), DFunLike.coe u.s (k, i_1) ∈ q14 (q29.run (q41.run (q62.run (q65.run i))))) ∧ ∀ p ∈ q42 (q62.run (q65.run i)), ∃ (c : Fin (q7 (q13.run (q29.run (q41.run (q62.run
        (q65.run i))))))), f c = Wire.push u.s u.c p) q80 q238 :); have q242 := (fun (q240 : ShelfModel.Sample) => q0 _ _ _ (q30 (q41.run (q62.run (q65.run q240)))) _ (q63 (q65.run q240)) (q66 q240) (q67 q240) (q69 q240) :);
        (Transfer.doneBase q65.stage _ (Transfer.finish _ _ q239 q242) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℕ) q244 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65.stage Type ℕ) q246 :) :); (Transfer.dischargeProof _ _ _ e _ q64 q248 :) :); (Transfer.dischargeProof _ _ _ b _ q61 q249 :) :); (Transfer.discharge _ _ (Menu A) _ _ q40 q250 :) :);
        (Transfer.dischargeProof _ _ _ a _ q28 q251 :) :); (Transfer.discharge _ _ (HFinset (HFin cols)) _ _ q12 q252 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q256 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q258 :)
      exact Transfer.doneClose _ _ q260); rename_i qc0; clear A qc0 furnish g small e extent cols deck b a; intro extent A cols deck a g b e capture capture)
  classical
  let := Fintype.ofFinite A
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card (Fin extent × A) ≤ Fintype.card ↥deck from by simpa [Nat.card_eq_fintype_card] using a)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card (Fin (extent+1) × ↥g) ≤ Fintype.card (Fin cols) from by simpa)
  choose c h using fun i : Fin (extent+1) => Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin extent))) (n := i.val) (by simp)
    (by simp; omega)
  let r := s.trans (Function.Embedding.subtype _)
  refine ⟨Function.extend t (fun x => Wire.push r (c x.1) x.2) (fun _ => Equiv.refl _), ?_⟩
  intro n m
  let i : Fin (extent+1) := ⟨n,by omega⟩
  exact ⟨⟨r,c i,Equiv.refl _⟩,(h i).2.2,fun _ _ => (s _).2, fun p l =>
    ⟨t (i,⟨p,l⟩),t.injective.extend_apply _ _ _⟩⟩

theorem bundle (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (g : Menu A) (small : locTier.Mod (HFinset.card g)) :
    ∃ (W : C.Obj) (X : Board A W) (m : G.R), Stack V W ∧ Surf water g X m ∧
      Smooth water X m ∧ Loud X m := by
  obtain ⟨f,k⟩ := furnish g small
  obtain ⟨W,s,⟨w⟩⟩ := winner coarse go np f
  obtain ⟨u,h,d,t⟩ := k _ w.fits.2
  have m S : block u S ⊆ deck := by
    intro j v; obtain ⟨b,_,i,_,rfl⟩ := (mem u ..).mp v; exact d ..
  have c S : HFinset.card (block u S) = HFinset.card S * HFinset.card w.S := by rw [card,h]
  have l : Legal w.zoom := w.legal_zoom
  have r := drag_reads u w.zoom_reads
  refine ⟨W,drag u w.zoom,w.mass,s,?_,?_,?_⟩
  · refine ⟨coarse,w.raw.mass,w.size.2.1,w.size.2.2.1,w.size.2.2.2,
      by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drag I) (legal_auto W I)) (legal_auto A I)) (legal_auto Sheet I)) (legal_auto Col I)) (legal_auto Row I)) (legal_auto Reed I))
           (legal_auto u I)) (l I), ⟨_,w.high.2,w.high.1,fun _ _ => w.zoom_bound ..⟩,r,?_,?_,?_,?_⟩
    · intro S; rw [drag_ex u w.zoom_reads l]; exact w.zoom_escape (m _) (c S)
    · intro S i hi a; rw [drag_ex u w.zoom_reads l]; exact w.zoom_tail (m _) (c S) hi a
    · intro S p pg a
      apply gate_of_focus r a; intro b
      obtain ⟨j,eq⟩ := t p pg
      rw [drag_gate u w.zoom_reads l, ← eq]; exact w.zoom_gate (m S) j (eq.symm ▸ push_focus u b)
    · intro S p; rw [drag_perm u w.zoom_reads l]; exact w.zoom_perm (m S) _ (move_local u d p)
  · intro a b e v g; rw [drag_gap u w.zoom_reads l]
    exact w.zoom_rect (m _) (m _) (m _) (m _) (rect u g)
  · intro i; rw [drag_ex u w.zoom_reads l]
    exact w.zoom_loud (m _) (by rw [c]; (suffices q0 : ∀ {A : Type} (i : A) (capture : ℕ) (capture_1 : Finset (Fin capture)), Finset.card {i} * Finset.card capture_1 = Finset.card capture_1 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q16 := @instMulHy._proof_1 ℕ instMulNat (HFinset.card {i}) (HFinset.card w.S)
                                            have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                              (q6 : Rep q4.stage i q5) => have q32 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage cols q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q7
                                              (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ Col _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :);
                                              have q31 := (fun (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q7 (q13.run i)))) (q15 : Rep q13.stage w.S q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (@HFinset.instSingletonEl._proof_1 A i) _ (@Transfer.Prog.models_push _ _ _ A _ i _ _ q17 (@Rep.reidx _ A _ i q5 q6 q13)) :); have q19 := (@Transfer.Prog.models_push q13.stage
                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({i}) (fun i => ⟨PUnit.unit, q2 (q4.run
                                              (q13.run i))⟩) (fun i => {q5 (q13.run i)}) q17 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 A ({i})) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                              ℕ) (fixed ℕ) _ (HFinset.card {i}) _ (fun i => Finset.card {q5 (q13.run i)}) (@Transfer.Prog.models_empty q13.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ Col _ (fun i => Fin (q7 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                              (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ _ _ _ q7 q8 q13))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                              (HFinset Col) _ w.S _ q14 q22 q15 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col w.S) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                              (HFinset.card w.S) _ (fun i => Finset.card (q14 i)) q21 q24 :); have q26 := (Transfer.tr_eq _ _ _ (HFinset.card w.S) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q25) q24 :); have q29 := (fun
                                              (q27 : ShelfModel.Sample) => @q0 (q2 (q4.run (q13.run q27))) (q5 (q13.run q27)) (q7 (q13.run q27)) (q14 q27) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q26 q29) :) :);
                                              (Transfer.discharge _ _ Mask _ _ q12 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q32 :) :); (Transfer.discharge _ _ _ _ _ q3 q34 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
                                            exact Transfer.doneClose _ _ q37); rename_i qc0; clear A qc0 bundle g small k u h d t m c r i; intro A i capture capture); simp)
