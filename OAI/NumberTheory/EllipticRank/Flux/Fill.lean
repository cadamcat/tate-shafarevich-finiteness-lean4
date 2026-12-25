-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Offers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj Harp
open scoped Finset
open scoped Classical

variable {T : NSA.Obj.{0}} {α : Type*}

private theorem signs₀ {I : Type} [Fintype I] (x : ℝ) (h : |x| ≤ Nat.card I) :
    ∃ p : I → Prop, |(∑ i : I, if p i then (1:ℝ) else -1) - x| ≤ 2 := by
  rw [Nat.card_eq_fintype_card, ←Finset.card_univ] at h
  let k := (x + (#(Finset.univ : Finset I)))/2
  have hk : 0 ≤ k := by dsimp only [k]; linarith [(abs_le.mp h).1]
  have kl : ⌊k⌋₊ ≤ #(Finset.univ : Finset I) := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact le_trans (Nat.floor_le hk) (by dsimp only [k]; linarith [(abs_le.mp h).2])
  obtain ⟨s,-,c⟩ := Finset.exists_subset_card_eq kl
  refine ⟨fun i => i ∈ s,?_⟩
  suffices |(∑ i : I, ((if i ∈ s then (2:ℝ) else 0)-1)) - x| ≤ 2 by
    convert this using 1
    congr! 2
    apply Finset.sum_congr rfl
    intro i _
    by_cases w : i ∈ s <;> simp [w]
    norm_num
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [c]
  rw [←Finset.card_univ,abs_le]
  constructor <;> linarith [Nat.floor_le hk,Nat.lt_floor_add_one k,
    show k = (x + (#(Finset.univ : Finset I)))/2 from rfl]

set_option maxHeartbeats 4000000 in
theorem signs [Testable T] (x : T → z.G.R) (hx : Legal x)
    (h : ∀ t, |x t| < z.G.res (hcard I)) :
    ∃ p : T ⟶ᵢ IPred I,
      ∀ t, |(Scale.sum fun i => if i ∈ p t then (1:z.G.R) else -1) - x t| ≤ 2 := by
  have hi := z.G.small_hFinite I
  obtain ⟨g,hg⟩ := hx.approxRes
  have b (t) : |g t| ≤ hcard I := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := ieval g t
     let q3 := |q2|
     let q4 : (Hy ℝ) := hnatCast (hcard I)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Scale.R.val (x t)
     let q8 := |q7|
     let q9 := Scale.res z.G q4
     let q10 := Scale.R.val q9
     let q12 := Tropic.Op.neg q6 q2
     let q13 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q15 := Tropic.Step.zero q6
     have q16 := Tropic.X.NF.sub _ q15 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q2) rfl (Tropic.X.NF.atom q6 q2) q14
     have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q19 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18)
     have q20 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q17 q19
     have q21 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q12) (Tropic.X.NF.atom q6 q3) q16 q20
     let q23 := Tropic.Op.sub q6 q10 q8
     have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q26 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q24 q17 q25
     let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18)
     have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q33
     have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q4) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q4) q34
     have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31
     have q39 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q38
     have q40 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q37 q39
     let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q13
     have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q38 q41
     have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q40 q42
     let q44 := Tropic.Op.neg q6 q7
     let q45 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := Tropic.X.NF.sub _ q15 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q7) rfl (Tropic.X.NF.atom q6 q7) q46
     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q49 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q49
     have q51 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q50
     have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q48 q51
     have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q8 q44) (Tropic.X.NF.atom q6 q8) q47 q52
     have q54 := Tropic.X.D.good _ true q23 false _ _ q53 (Tropic.Op.maxY q6 q7 q44)
     let q56 := Tropic.Step.two q6
     let q57 := q2 - q7
     have q58 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     let q59 := Tropic.Step.one q6
     have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) q59) (@Iff.refl _) q58
     have q61 := Tropic.Step.cmp_link q6 (Scale.v z.G) (Ej 50) q59 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q60)
     let q62 := q4 - q10
     let q63 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q59) fun h => Ej 50) (Tropic.fork q6 2 (fun h => q57) (Tropic.fork q6 3 (fun h => q23) fun h => q62)) }
     let q64 := Tropic.Mag.join q6 (Ej 0) (Scale.v z.G)
     have q65 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q64)
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q63 1 (Ej 50) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q63 0 q59 7 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q60) q65
     have q67 := Tropic.checked q6 q63 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q63 0 q59 7 rfl rfl) _ _ (Tropic.spot_intro q6 q63 1 (Ej 50) 7 rfl rfl) q60 q61 _ q66 q67
     have q69 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q59 q57) (@Iff.refl _) (hg t)
     have q73 := fun (q70 : Tropic.Good q6 false false q23) => have q71 := (@Iff.mpr _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q10 q8) (Tropic.Step.of_zero _ _ true q70) :);
       (@Iff.mp (Scale.R.val |x t| < q10) _ (Tropic.Op.ltNot q6 q8 q10) (Iff.mp (@RTrop.lt z.G (|x t|) q9) (h t)) q71 :)
     have q74 := Tropic.X.G.sub q6 (XRTrop.residue z.G) q10 q8 q23 (XRTrop.val z.G q9) (XRTrop.val z.G (|x t|)) (Tropic.Op.subRow q6 q10 q8)
     have q75 := Tropic.spot_intro q6 q63 0 q59 7 rfl rfl
     have q76 := Tropic.spot_intro q6 q63 3 q23 7 rfl rfl
     have q77 := Tropic.X.G.lower _ _ _ q74 rfl q73
     have q78 := Tropic.Mag.weak q6 q63 q64 (Scale.v z.G) q59 (Tropic.Pack.spot (Nat.pow 7 0)) q75 q23 (Tropic.Pack.spot (Nat.pow 7 3)) q76 q77 q61 q65
     have q82 := fun (q55 : Tropic.Cmp q6 q56 q23 q57) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (Tropic.spot_intro q6 q63 2 q57 7 rfl rfl) q55 q73 (Tropic.Mag.twoMark q6 q64) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q63 2 q57 7 rfl rfl) _ _ (Tropic.spot_intro q6 q63 0 q59 7 rfl rfl) q69 (Tropic.Step.cmp_link _ _ _ _ q55 q73) _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) (@Tropic.checked q6 q63 _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q80) :)
     let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q13
     have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q83
     have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q46 q84
     have q86 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q7) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q7) q85
     let q87 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q83 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q45)
     have q88 := Tropic.X.D.small q6 true q23 false q57 q87 q86 q82
     have q93 := fun (q89 : Tropic.Promo q6 false q23 q62) => have q90 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q89) q73 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q63 4 q62 7 rfl rfl) _ _ q75 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q4) (@Scale.small_mod _ I qi2))) q90 _ (@Tropic.Mag.plus q6 q63 q64 _ q78 _
       (@Tropic.Mag.weak q6 q63 q64 q56 q23 _ q76 q62 _ (Tropic.spot_intro q6 q63 4 q62 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q73 (Tropic.Mag.twoMark q6 q64))) (@Tropic.checked q6 q63 _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q91) :)
     let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q96 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31
     have q97 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q96
     have q98 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q95 q97
     have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q4 q10) (Tropic.X.NF.atom q6 q4) (Tropic.X.NF.atom q6 q10) q98
     let q100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q94
     have q101 := Tropic.X.D.lack q6 q23 false q62 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q96 q100) q99 q93
     have q102 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q87 q100
     have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q96 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q87)
     have q104 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q102 q103
     have q105 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q50 q96
     have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q48 q84
     have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q100 q83
     have q108 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q100 q87 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q45) q83 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q83) q106 q107
     let q109 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q96 q50
     have q110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q109 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q83)
     have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q105 q108 q110
     have q112 := Tropic.X.D.plus _ _ _ _ _ _ q54 (Tropic.X.D.plus _ _ _ _ _ _ q88 q101 q104) q111
     have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q50
     have q114 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q96 q50 q38 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q50 q32 q113
     have q115 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q100
     have q116 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q100 q83 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q100 q14 q115
     have q117 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q50 q100
     have q118 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q38 q41 q109 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q83) q50 q100 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q100) q114 q116 q117
     have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q94)
     have q122 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q120 q121
     have q123 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q8) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q8) q122
     have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q124 q95 q25
     have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q14 q19
     have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q2) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q2) q130
     have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q24 q14 q25
     have q134 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q38 q83
     have q135 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q18) q83 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨1, 0, 0⟩) q18)) q38 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q38 q83) q40 q134
     have q136 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q41
     have q137 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q45) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q45) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6)) q41 q46 q136
     have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q100 q41
     let q139 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q45)
     have q140 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q100 q139 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q45) q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q41) q137 q138
     have q141 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q109 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q41)
     have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q105 q140 q141
     have q143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q46 q51
     have q144 := Tropic.X.NF.sub q6 q8 q7 (Tropic.Op.sub q6 q8 q7) q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q45) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) q45)) (Tropic.Op.subRow q6 q8 q7) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q7) q143
     have q145 := Tropic.X.D.good _ true q23 false _ _ q144 (Tropic.Op.maxX q6 q7 q44)
     have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q17 q46 q25
     have q147 := Tropic.X.D.negate q6 true q23 q87 q139 (Tropic.X.D.small _ true _ true _ _ q86 q82) q146
     have q148 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q139 q100
     have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q96 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q139)
     have q150 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q148 q149
     have q151 := Tropic.X.D.plus _ _ _ _ _ _ q145 (Tropic.X.D.plus _ _ _ _ _ _ q147 q101 q150) q142
     have q152 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q17 q115
     have q153 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q38 q83 q109 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q100 q41) q50 q100 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q50 q100) q114 q152 q117
     have q157 := fun (q1 : ¬q3 ≤ q4) => have q30 := (fun (q28 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q4) (@Tropic.Step.sign_cover q6 _ q28)) :);
       have q36 := (Tropic.X.D.good _ _ q23 _ _ _ q35 (Classical.byContradiction q30) :); have q128 := (fun (q11 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q3 q2)) => have q22 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q3 q12) true
       (Tropic.Op.maxComp q6 q2 q12 q11) :); have q27 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q21 q22) q26 :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q27 q36 q43) q112 q118 :);
       have q126 := (@Iff.mpr _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q10 q8) (Tropic.X.D.doneNeg _ _ _ _ _ q119 q123 q125) :); (@Iff.mp (Scale.R.val |x t| < q10) _ (Tropic.Op.ltNot q6 q8 q10) (Iff.mp (@RTrop.lt z.G (|x t|) q9)
       (h t)) q126 :) :); have q129 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q128) :); have q133 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q131 q129) q132 :); have q154 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q133 q36 q135) q151 q153 :); have q155 := (@Iff.mpr _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q10 q8) (Tropic.X.D.doneNeg _ _ _ _ _ q154 q123 q125) :);
       (@Iff.mp (Scale.R.val |x t| < q10) _ (Tropic.Op.ltNot q6 q8 q10) (Iff.mp (@RTrop.lt z.G (|x t|) q9) (h t)) q155 :)
     exact Classical.byContradiction q157)
  obtain ⟨p,hp⟩ : ∃ p : T ⟶ᵢ IPred I,
      ∀ t, |(hsum fun i => if i ∈ p t then 1 else -1) - g t| ≤ 2 := by
    (suffices q0 : ∀ {x14 : Type}, ∀ (x15 : Finite x14), ∀ {x16 : Type}, ∀ (x17 : x16 → ℝ), (∀ (t : x16), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x17 t)) (Nat.cast (Nat.card x14))) → @Exists (x16 → x14 → Prop) (fun
       (p : x16 → x14 → Prop) => ∀ (t : x16), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval x14 (@FMeasure.count x14 (@Finset.univ x14 (@Fintype.ofFinite x14 (HFinset.univ._proof_1
       ⟨⟨PUnit.unit, x14⟩, x15⟩)))) (fun i => if p t i then 1 else -1)) (x17 t))) (Nat.cast (nat_lit 2))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q35 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fun (ρ : (_ : PUnit.{1}) × Type) => Nat.card ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ)) := hcard._proof_1 I
        have q38 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty
          (hcard I)) (fixed ℝ)) := @hnatCast._proof_1 ℝ Real.instNatCast (hcard I)
        have q71 : (@Transfer.Prog.Fits ({ ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2
          (HFinset.univ._proof_1 ρ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) hi)
          (HFinset I)) := @HFinset.univ._proof_2 _ hi
        have q74 : (Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => FMeasure ρ.1.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => FMeasure.count ρ.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
          (HFinset.univ I)) (HMeasure I)) := @HMeasure.count._proof_1 I (HFinset.univ I)
        have q101 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => -ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (OfNat.ofNat
          (nat_lit 1))) (fixed ℝ)) := @instNegHy._proof_1 ℝ Real.instNeg (OfNat.ofNat (nat_lit 1))
        have q120 : (Nat.AtLeastTwo (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1))) := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc (OfNat.ofNat (nat_lit 0)))
        have q138 : (∀ (q1 : ShelfModel.Stage), Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std Type) T) (std Type) I) (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun
          (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := fun (q1 : ShelfModel.Stage) =>
          have q136 : (∀ (q2 : ShelfModel.Sample → Type), Rep q1 (α := fun (i : ShelfModel.Sample) => Type) I q2 → Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std Type) T) (∃ (x : NSA.Obj.El (Arr T
            (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (fun
          (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 (α := fun (i : ShelfModel.Sample) => Type) I q2) =>
          have q4 : (Transfer.Tr q1 (Fact (IsHFinite I)) fun (i : ShelfModel.Sample) => Finite (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q2 i)).2) := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :);
          have q135 : (∀ (q5 : Reidx q1), (∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) → Transfer.Need q5.stage (Transfer.charge ShelfModel.Stage.first (std Type) T) (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum
            (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2
          (q5.run i))) => have q133 : (∀ (q7 : ShelfModel.Sample → Type), Rep q5.stage (α := fun (i : ShelfModel.Sample) => Type) T q7 → Transfer.Need q5.stage ShelfModel.Stage.first (∃ (x : NSA.Obj.El (Arr T
                            (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (fun
          (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage (α := fun (i : ShelfModel.Sample) => Type) T q7) =>
          have q9 : (Rep q5.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type)
            (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (std ℝ))) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 i)) ℝ)) → Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 i)) ℝ)) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) _ _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ T _ q7 (@Transfer.Prog.models_empty _) q8) (@Transfer.tr_std _ Type ℝ)) :);
          have q131 : (∀ (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q7 (q10.run i) → ℝ), Rep q10.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run i) → ℝ) g q11 → Transfer.Need q10.stage ShelfModel.Stage.first
            (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (fun
          (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q7 (q10.run i) → ℝ) (q12 : Rep q10.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run i) → ℝ) g q11) =>
          have q42 : (∀ (q13 : NSA.Obj.El T) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q7 (q10.run (q14.run i))), Rep q14.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run (q14.run i))) q13 q15 → Transfer.Tr q14.stage
            (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ).snd (β := fun (x : PUnit.{1}) => ℝ) ≤ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval g q13|)
            (hnatCast (hcard I)))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℝ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℝ) () |q11 (q14.run i) (q15 i)|) (Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i)))))))) : ℝ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) =>
            ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () |q11 (q14.run i) (q15 i)|) (Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i))))))) : ℝ)) := (fun (q13 : NSA.Obj.El T) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q7
          (q10.run (q14.run i))) (q16 : Rep q14.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run (q14.run i))) q13 q15) =>
          have q24 : (∀ (q17 : ShelfModel.Stage), Transfer.Need q17 (Transfer.charge ShelfModel.Stage.first (std ℝ) (ieval g q13)) (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (ieval g q13)) (fixed ℝ))) := (fun (q17 : ShelfModel.Stage) =>
          have q22 : (∀ (q18 : ShelfModel.Sample → ℝ), Rep q17 (α := fun (i : ShelfModel.Sample) => ℝ) (ieval g q13) q18 → Transfer.Need q17 ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) =>
            ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (ieval g q13)) (fixed ℝ))) := (fun
          (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 (α := fun (i : ShelfModel.Sample) => ℝ) (ieval g q13) q18) =>
          have q20 : (Transfer.Prog.Models q17 (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (ieval g q13)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℝ) () (q18 i)) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (ieval g q13) _ q18 (@Transfer.Prog.models_empty q17) q19 :);
          have q21 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (ieval g q13)) (fixed ℝ)) := (Transfer.Prog.fits _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.2|) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :);
          (Transfer.doneBase q17 _ q21 :) :); have q23 : (Transfer.Need q17 (Transfer.charge ShelfModel.Stage.first (std ℝ) (ieval g q13)) (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun
                                                (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (ieval g q13))
                                                (fixed ℝ))) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q22 :); (q23 :) :);
          have q25 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (ieval g q13)) (fixed ℝ)) := (Transfer.doneClose _ _ q24 :);
          have q26 : (|ieval g q13| = Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.2|) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (ieval g q13)) (fixed ℝ) q25) := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval g q13) :);
          have q27 : (Transfer.Prog.Models q14.stage (Γ := (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type)
            (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (std ℝ)) g) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) () (q7 (q10.run (q14.run i)))) ℝ) (q11 (q14.run i))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (fixed ℝ)) _ g _ (fun (i : ShelfModel.Sample) =>
          q11 (q14.run i)) (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ T _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ T _ (Rep.reidx q8 q10) q14)) (@Transfer.tr_std _ Type ℝ))
          (Rep.reidx q12 q14) :); have q28 : (Transfer.Prog.Models q14.stage (Γ := (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                    (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                    Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Transfer.Prog.push
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (fun
                                    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) =>
                                    ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                    Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                    (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T
                                    (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty T) (std ℝ)) g) q13) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                    (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                    (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                    (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                    (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q14.run i)))) ℝ) (q11 (q14.run i)))
                                    (q15 i)) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T _ q13 _ q15 q27 q16 :);
          have q29 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (fixed ℝ))
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T)
            (fixed ℝ)) g) q13) (fixed ℝ)) := (@ieval._proof_1 T (fixed ℝ) g q13 :); have q30 : (Rep q14.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
                                                                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                      (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
                                                                                      (x : PUnit.{1}) => Type) () (q7 (q10.run (q14.run i)))) ℝ) (q11 (q14.run i))) (q15 i)).1.1.2) (Transfer.Prog.read
                                                                                      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun
                                                                                      (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
                                                                                      (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T
                                                                                      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (fixed ℝ))
                                                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
                                                                                      (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (fixed ℝ)) g) q13) (fixed ℝ) q29) fun (i : ShelfModel.Sample) => (Sigma.mk
                                                                                      (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q14.run i)))) ℝ) (q11 (q14.run i)))
                                                                                      (q15 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun
                                                                                      (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q14.run i)))) ℝ) (q11 (q14.run i)))
                                                                                      (q15 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 T (fixed ℝ) g q13) _ q28 :);
          have q31 : (Transfer.Prog.Models q14.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (ieval g q13)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℝ) () (q11 (q14.run i) (q15 i))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (ieval g q13) _ (fun (i : ShelfModel.Sample) => q11 (q14.run i) (q15 i))
          (@Transfer.Prog.models_empty q14.stage) q30 :); have q32 : (Rep q14.stage (α := fun (i : ShelfModel.Sample) => ℝ) |ieval g q13| fun (i : ShelfModel.Sample) => |Sigma.snd (β := fun (x : PUnit.{1}) => ℝ) (Sigma.mk (β := fun
                                                            (ρ : PUnit.{1}) => ℝ) () (q11 (q14.run i) (q15 i)))|) := (Transfer.rep_rewrite _ _ _ q26 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q31) :);
          have q33 : (Transfer.Prog.Models q14.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval g q13|) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℝ) () |q11 (q14.run i) (q15 i)|) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (|ieval g q13|) _ (fun (i : ShelfModel.Sample) => |q11 (q14.run i) (q15 i)|)
          (@Transfer.Prog.models_empty q14.stage) q32 :); have q34 : (Transfer.Prog.Models q14.stage (Γ := (_ : PUnit.{1}) × Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
                                                            fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q2 (q5.run (q10.run (q14.run i))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type)
          (GermKit.U.standard Type) _ I _ (fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) :);
          have q36 : (Rep q14.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fun (ρ : (_ : PUnit.{1}) × Type) => Nat.card ρ.2)
            (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℕ) q35) fun (i : ShelfModel.Sample) => Nat.card (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q2 (q5.run
            (q10.run (q14.run i))))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q34 :);
          have q37 : (Transfer.Prog.Models q14.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (hcard I)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (Nat.card (q2 (q5.run (q10.run (q14.run i)))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (hcard I) _ (fun (i : ShelfModel.Sample) => Nat.card (q2 (q5.run (q10.run
          (q14.run i))))) (@Transfer.Prog.models_empty q14.stage) q36 :); have q39 : (Rep q14.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun
                                                                            (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (hcard I)) (fixed ℝ) q38) fun
                                                                            (i : ShelfModel.Sample) => Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.card (q2 (q5.run (q10.run
                                                                            (q14.run i)))))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q37 :);
          have q40 : (Transfer.Prog.Models q14.stage (Γ := (_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty |ieval g q13|) (hnatCast (hcard I))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () |q11 (q14.run i) (q15 i)|)
            (Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i))))))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun (i : ShelfModel.Sample) => Nat.cast (Nat.card (q2 (q5.run
          (q10.run (q14.run i)))))) q33 q39 :); have q41 : (Transfer.Tr q14.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ).snd
                                                  (β := fun (x : PUnit.{1}) => ℝ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ)
                                                  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval g q13|) (hnatCast (hcard I)))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd
                                                  (β := fun (x : PUnit.{1}) => ℝ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () |q11
                                                  (q14.run i) (q15 i)|) (Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i)))))))) : ℝ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) =>
                                                  ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () |q11 (q14.run i) (q15 i)|) (Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i))))))) : ℝ)) := (Transfer.Prog.tr_readProp _ (fun
          (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => LE.le (α := ℝ) ρ.1.2 ρ.2) _ _ q40 :); (q41 :) :);
          have q43 : (Transfer.Tr q10.stage (∀ (x : NSA.Obj.El T), |ieval g x| ≤ hnatCast (hcard I)) fun (i : ShelfModel.Sample) => ∀ (y : q7 (q10.run i)), |q11 i y| ≤ Nat.cast (Nat.card (q2 (q5.run (q10.run i))))) := (Transfer.tr_all _ _
          (fun (t : NSA.Obj.El T) => |ieval g t| ≤ hnatCast (hcard I)) (fun (i : ShelfModel.Sample) (t : q7 (q10.run i)) => |q11 i t| ≤ Nat.cast (Nat.card (q2 (q5.run (q10.run i))))) (Rep.reidx q8 q10) q42 :);
          have q130 : (∀ (q44 : Reidx q10.stage), (∀ (i : ShelfModel.Sample) (t : q7 (q10.run (q44.run i))), |q11 (q44.run i) t| ≤ Nat.cast (Nat.card (q2 (q5.run (q10.run (q44.run i)))))) → Transfer.Need q44.stage ShelfModel.Stage.first
            (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (fun
          (q44 : Reidx q10.stage) (q45 : ∀ (i : ShelfModel.Sample) (t : q7 (q10.run (q44.run i))), |q11 (q44.run i) t| ≤ Nat.cast (Nat.card (q2 (q5.run (q10.run (q44.run i)))))) =>
          have q46 : (Transfer.Prog.Models q44.stage (Γ := (_ : PUnit.{1}) × Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => Type) () (q7 (q10.run (q44.run i)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ T _ (fun (i : ShelfModel.Sample) => q7 (q10.run (q44.run i)))
          (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q8 q10) q44) :); have q47 : (Rep q44.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                                                           (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                                                                           (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type)
                                                                                           (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (std Prop))) fun
                                                                                           (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
                                                                                           (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q2 (q5.run (q10.run
                                                                                           (q44.run i))))) Prop)) → Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type)
                                                                                           (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q2 (q5.run (q10.run (q44.run i))))) Prop)) := (Transfer.Prog.rep_readType _ (fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ I _
          (Rep.reidx (Rep.reidx q3 q5) q10) q44)) (@Transfer.tr_std _ Type Prop)) :); have q48 : (Transfer.Prog.Models q44.stage (Γ := (_ : (_ : PUnit.{1}) × Type) × Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                                        (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                                        (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                                                                        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q7 (q10.run (q44.run i)))) (q2 (q5.run (q10.run (q44.run i))) → Prop)) := (Transfer.Prog.models_push _
          (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) _ (IPred I) _ (fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run i))) → Prop) q46 q47 :);
          have q49 : (Rep q44.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I))) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q7 (q10.run (q44.run i)))) (q2 (q5.run (q10.run (q44.run i))) → Prop))) → Sigma.snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q7 (q10.run (q44.run i)))) (q2 (q5.run (q10.run
            (q44.run i))) → Prop))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) _ _ q48 :);
          have q125 : (∀ (q50 : NSA.Obj.El (Arr T (IPred I))), ∀ (q51 : Reidx q44.stage), ∀ (q52 : (i : ShelfModel.Sample) → q7 (q10.run (q44.run (q51.run i))) → q2 (q5.run (q10.run (q44.run
            (q51.run i)))) → Prop), (Rep q51.stage q50 q52) → @Transfer.Tr q51.stage (∀ (x : NSA.Obj.El T), |(hsum fun i => if i ∈ ieval q50 x then 1 else -1) - ieval g x| ≤ 2) (fun (i : ShelfModel.Sample) => ∀ (y : q7 (q10.run (q44.run
            (q51.run i)))), @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run
            (q51.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run i)))))))) (fun i_1 => if q52 i y i_1 then 1 else -1)) (q11 (q44.run (q51.run i)) y))) (Nat.cast 2))) := (fun (q50 : NSA.Obj.El (Arr T (IPred I)))
          (q51 : Reidx q44.stage) (q52 : (i : ShelfModel.Sample) → q7 (q10.run (q44.run (q51.run i))) → q2 (q5.run (q10.run (q44.run (q51.run i)))) → Prop) (q53 : Rep q51.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run (q44.run
          (q51.run i))) → q2 (q5.run (q10.run (q44.run (q51.run i)))) → Prop) q50 q52) => have q123 : (∀ (q54 : NSA.Obj.El T), ∀ (q55 : Reidx q51.stage), ∀ (q56 : (i : ShelfModel.Sample) → q7 (q10.run (q44.run (q51.run
                                                                                            (q55.run i))))), (Rep q55.stage q54 q56) → @Transfer.Tr q55.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ =>
                                                                                            ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                                                                            (fixed ℝ) Transfer.Prog.empty |(hsum fun i => if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54|) 2)) (fun (i : ShelfModel.Sample) => @LE.le ℝ _
                                                                                            (@Sigma.snd (PUnit.{1}) (fun ρ => ℝ) (@Sigma.fst ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk
                                                                                            (PUnit.{1}) (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count
                                                                                            (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2
                                                                                            (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run
                                                                                            (q55.run i))) (q56 i))))) (Nat.cast 2)))) (@Sigma.snd ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk
                                                                                            (PUnit.{1}) (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count
                                                                                            (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2
                                                                                            (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run
                                                                                            (q55.run i))) (q56 i))))) (Nat.cast 2))))) := (fun (q54 : NSA.Obj.El T) (q55 : Reidx q51.stage) (q56 : (i : ShelfModel.Sample) → q7 (q10.run
          (q44.run (q51.run (q55.run i))))) (q57 : Rep q55.stage (α := fun (i : ShelfModel.Sample) => q7 (q10.run (q44.run (q51.run (q55.run i))))) q54 q56) =>
          have q64 : (∀ (q58 : ShelfModel.Stage), Transfer.Need q58 (Transfer.charge ShelfModel.Stage.first (std ℝ) ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
            (nat_lit 1)) - ieval g q54)) (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun
            (x : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54)) (fixed ℝ))) := (fun
          (q58 : ShelfModel.Stage) => have q62 : (∀ (q59 : ShelfModel.Sample → ℝ), Rep q58 (α := fun (i : ShelfModel.Sample) => ℝ) ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
                                        (nat_lit 1)) - ieval g q54) q59 → Transfer.Need q58 ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd
                                        (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat
                                        (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54)) (fixed ℝ))) := (fun (q59 : ShelfModel.Sample → ℝ) (q60 : Rep q58 (α := fun (i : ShelfModel.Sample) => ℝ) ((hsum (I := I) fun
          (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54) q59) =>
          have q61 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54)) (fixed ℝ)) := (Transfer.Prog.fits _ (fun
          (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.2|) _ (fixed ℝ) _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ _ _ q59 (@Transfer.Prog.models_empty q58) q60) (@Transfer.tr_std q58 Type ℝ) :);
          (Transfer.doneBase q58 _ q61 :) :); have q63 : (Transfer.Need q58 (Transfer.charge ShelfModel.Stage.first (std ℝ) ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
                                                (nat_lit 1)) - ieval g q54)) (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|)
                                                (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat
                                                (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54)) (fixed ℝ))) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℝ) q62 :); (q63 :) :);
          have q65 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HSub.hSub (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat
            (nat_lit 1) else -OfNat.ofNat (nat_lit 1))) (ieval g q54)) (fixed ℝ)) := (@instSubHy._proof_1 ℝ Real.instSub (hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
          (nat_lit 1)) (ieval g q54) :); have q66 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) => ℝ) (fun
                                           (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) => FMeasure.eval (I := ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun
                                           (ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => FMeasure ρ.2) (HMeasure I)
                                           (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I))) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count
                                           (HFinset.univ I)))) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1))) (fixed ℝ)) := (@HMeasure.eval._proof_1 I (HMeasure.count
          (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) :);
          have q67 : (Transfer.Prog.Models q55.stage (Γ := (_ : PUnit.{1}) × Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => Type) () (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ I _ (fun (i : ShelfModel.Sample) => q2
          (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q5) q10) q44) q51) q55) :);
          have q69 : (∀ (q68 : ShelfModel.Sample), Finite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run q68))))))) := (fun (q68 : ShelfModel.Sample) => q6 (q10.run (q44.run (q51.run (q55.run q68)))) :);
          have q70 : (Transfer.Prog.Models q55.stage (Γ := { ρ : (_ : PUnit.{1}) × Type // Finite (ρ.snd (β := fun (x : PUnit.{1}) => Type)) }) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite
            (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) hi) fun (i : ShelfModel.Sample) => ⟨Sigma.mk (β := fun
            (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))), q69 i⟩) := (@Transfer.Prog.models_assumeProof q55.stage ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.2) _
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) hi (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run
          (q51.run (q55.run i))))))) q69 q67 :); have q72 : (@Rep q55.stage (HFinset I) (fun (i : ShelfModel.Sample) => @Finset ((@Subtype.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
                                                   Type) => Finite (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run
                                                   (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage
                                                   (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))) (q69 i)).1.2)) (@Transfer.Prog.read ({ ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun
                                                   (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2 (HFinset.univ._proof_1 ρ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                   Finite ρ.2) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) hi) (HFinset I) q71) (fun (i : ShelfModel.Sample) => @Finset.univ
                                                   ((@Subtype.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Finite (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) ρ))
                                                   (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run
                                                   (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))) (q69 i)).1.2)
                                                   (@Fintype.ofFinite ((@Subtype.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Finite (@Sigma.snd PUnit.{1} (fun
                                                   (x : PUnit.{1}) => Type) ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage
                                                   (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                   (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))) (q69 i)).1.2) _))) := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ hi) _ q70 :);
          have q73 : (@Transfer.Prog.Models q55.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.snd) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I)) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.snd) (⟨PUnit.unit, q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))⟩)
            (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))))))) := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Type) (fun
          (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun (i : ShelfModel.Sample) => Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2
          (q5.run (q10.run (q44.run (q51.run (q55.run i)))))))) q67 q72 :); have q75 : (@Rep q55.stage (HMeasure I) (fun (i : ShelfModel.Sample) => @FMeasure ((@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
                                                                              (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Finset (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                              Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))))
                                                                              (@Finset.univ (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))
                                                                              (@Fintype.ofFinite (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))) (q6
                                                                              (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))))).1.2))
                                                                              (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (Transfer.Prog.push
                                                                              ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
                                                                              (HFinset.univ I)) (HMeasure I) q74) (fun (i : ShelfModel.Sample) => @FMeasure.count ((@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
                                                                              (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Finset (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                              Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))))
                                                                              (@Finset.univ (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))
                                                                              (@Fintype.ofFinite (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))) (q6
                                                                              (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))))).1.2) ((@Sigma.mk
                                                                              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Finset (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) =>
                                                                              Type) ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51) q55 i))))))) (@Finset.univ (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))) (@Fintype.ofFinite (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))) (q6 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q44 (@Reidx.run
                                                                              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                                              (@Reidx.stage q1 q5) q10) q44) q51) q55 i)))))))).2))) := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q73 :);
          have q76 : (@Transfer.Prog.Models q55.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.snd) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I))) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.snd) (⟨PUnit.unit, q2 (q5.run (q10.run (q44.run (q51.run
            (q55.run i)))))⟩) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run
            (q55.run i))))))))))) := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))))
          (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run
          (q55.run i))))))))) q67 q75 :); have q91 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) =>
                                            ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
                                            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) =>
                                            ρ.1.2 → ρ.2) (Arr T (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
                                            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) q50) q54) (IPred I)) := (@ieval._proof_1 T (IPred I) q50 q54 :);
          have q105 : (∀ (q77 : NSA.Obj.El I), ∀ (q78 : Reidx q55.stage), ∀ (q79 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i))))))), (Rep q78.stage q77 q79) → @Rep q78.stage (fixed ℝ) (fun
            (i : ShelfModel.Sample) => (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.1.2) (if q77 ∈ ieval q50 q54 then 1 else -1) (fun (i : ShelfModel.Sample) => @ite ((@Sigma.mk (@Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg
            (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.1.2)
            ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.2) _ ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg
            (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.2)
            ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).2))) := (fun (q77 : NSA.Obj.El I) (q78 : Reidx q55.stage) (q79 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run
          (q44.run (q51.run (q55.run (q78.run i))))))) (q80 : Rep q78.stage (α := fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) q77 q79) =>
          have q81 : (@Eq (NSA.Obj.El (fixed ℝ)) (if q77 ∈ ieval q50 q54 then 1 else -1) (icond (truthData (q77 ∈ ieval q50 q54)) 1 (-1))) := (@ite_internal (fixed ℝ) (q77 ∈ ieval q50 q54) (Classical.propDecidable (q77 ∈ ieval q50 q54))
          (OfNat.ofNat (nat_lit 1)) (-OfNat.ofNat (nat_lit 1)) :); have q82 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) × ρ.1.1.2) (fun
                                                                     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) × ρ.1.1.2) => ρ.1.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) × ρ.1.1.2) =>
                                                                     if ρ.1.1.2 then ρ.1.2 else ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) =>
                                                                     ρ.1.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.1.2) (fixed ℝ) (Transfer.Prog.push
                                                                     ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                     (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData (q77 ∈ ieval q50 q54))) (OfNat.ofNat (nat_lit 1))) (-OfNat.ofNat (nat_lit 1)))
                                                                     (fixed ℝ)) := (@icond._proof_1 (fixed ℝ) (truthData (q77 ∈ ieval q50 q54)) (OfNat.ofNat (nat_lit 1)) (-OfNat.ofNat (nat_lit 1)) :);
          have q83 : (Transfer.Prog.Models q78.stage (Γ := (_ : PUnit.{1}) × Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => Type) () ℝ) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun (i : ShelfModel.Sample) => ℝ) (@Transfer.Prog.models_empty q78.stage)
          (@Transfer.tr_std q78.stage Type ℝ) :); have q84 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun
                                                    (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) =>
                                                    ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) I
                                                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                    (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
                                                    (fixed Prop)) (ieval q50 q54)) q77) (fixed Prop)) := (@ieval._proof_1 I (fixed Prop) (ieval q50 q54) q77 :);
          have q85 : (Rep q78.stage (α := fun (i : ShelfModel.Sample) => Type) I fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q5) q10) q44) q51) q55) q78 :); have q86 : (Transfer.Prog.Models q78.stage (Γ := (_ : PUnit.{1}) × Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                                           (GermKit.U.standard Type) Transfer.Prog.empty I) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q2 (q5.run (q10.run
                                                                                           (q44.run (q51.run (q55.run (q78.run i)))))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ I _ (fun
          (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) (@Transfer.Prog.models_empty q78.stage) q85 :);
          have q87 : (Transfer.Prog.Models q78.stage (Γ := (_ : (_ : PUnit.{1}) × Type) × Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => Type) () (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))))) Prop) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) _ (fixed Prop) _
          (fun (i : ShelfModel.Sample) => Prop) q86 (@Transfer.tr_std q78.stage Type Prop) :); have q88 : (Transfer.Prog.Models q78.stage (Γ := (_ : (_ : PUnit.{1}) × Type) × Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                                                 (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type)
                                                                                                 (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
                                                                                                 Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) (q2 (q5.run (q10.run (q44.run
                                                                                                 (q51.run (q55.run (q78.run i)))))) → Prop)) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
          (GermKit.U.standard Type) _ (IPred I) _ (fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ T _ _
          (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ T _ (@Rep.reidx _ _ _ T _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q44) q51) q55) q78)) (@Transfer.Prog.rep_readType _ _ _ _ _ q87) :);
          have q89 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) q50) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop)) (q52 (q55.run (q78.run i)))) := (Transfer.Prog.models_push _ (fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (IPred I)) _ q50 _ (fun (i : ShelfModel.Sample) => q52 (q55.run (q78.run i))) q88 (@Rep.reidx _ _ _ q50 _ (@Rep.reidx _ _ _ q50 q52 q53 q55) q78) :);
          have q90 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) T
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) =>
            Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) q50) q54) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run (q78.run i))))))) (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop)) (q52
            (q55.run (q78.run i)))) (q56 (q78.run i))) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T _ q54 _ (fun (i : ShelfModel.Sample) => q56 (q78.run i)) q89
          (@Rep.reidx _ T _ q54 q56 q57 q78) :); have q92 : (Rep q78.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                                   (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                                   (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                   Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run
                                                   (q44.run (q51.run (q55.run (q78.run i))))))) (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop)) (q52 (q55.run (q78.run i)))) (q56 (q78.run i))).1.1.2)
                                                   (Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) =>
                                                   ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
                                                   (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                   (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (IPred I)) q50) q54) (IPred I) q91) fun (i : ShelfModel.Sample) => (Sigma.mk
                                                   (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                                   (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                   (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run
                                                   (q78.run i))))))) (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop)) (q52 (q55.run (q78.run i)))) (q56
                                                   (q78.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                   Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun
                                                   (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                                   (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                   (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                                   (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run
                                                   (q78.run i))))))) (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))) → Prop)) (q52 (q55.run (q78.run i)))) (q56 (q78.run i))).2) := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 T (IPred I) q50 q54) _ q90 :); have q93 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                            Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Arr I (fixed Prop))
                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                            (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (ieval q50 q54)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
                                                            (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))))) Prop) (q52 (q55.run
                                                            (q78.run i)) (q56 (q78.run i)))) := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2)
          (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (ieval q50 q54) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2
          (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))))) Prop) (fun (i : ShelfModel.Sample) => q52 (q55.run (q78.run i)) (q56 (q78.run i))) q87 q92 :);
          have q94 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) I
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (ieval q50 q54)) q77) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
            (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q5.run (q10.run (q44.run (q51.run (q55.run (q78.run i)))))))) Prop) (q52 (q55.run (q78.run i)) (q56 (q78.run i))))
            (q79 i)) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) I _ q77 _ q79 q93 q80 :);
          have q95 : (Transfer.Prog.Models q78.stage (Γ := (_ : PUnit.{1}) × Prop) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Prop) (fixed Prop) Transfer.Prog.empty (ieval (ieval q50 q54) q77)) fun (i : ShelfModel.Sample) =>
            Sigma.mk (β := fun (ρ : PUnit.{1}) => Prop) () (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Prop) (fixed Prop) _ (ieval (ieval q50 q54) q77) _ (fun
          (i : ShelfModel.Sample) => q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i)) (@Transfer.Prog.models_empty q78.stage) (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q94) :);
          have q96 : (Transfer.Tr q78.stage (Transfer.Prog.readProp ((_ : PUnit.{1}) × Prop) (fun (ρ : (_ : PUnit.{1}) × Prop) => ρ.snd (β := fun (x : PUnit.{1}) => Prop)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Prop)
            (fixed Prop) Transfer.Prog.empty (ieval (ieval q50 q54) q77))) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Prop) () (q52 (q55.run (q78.run i)) (q56
            (q78.run i)) (q79 i)))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : PUnit.{1}) × Prop) => ρ.2) _ _ q95 :);
          have q97 : (Rep q78.stage (α := fun (i : ShelfModel.Sample) => Prop) (truthData (q77 ∈ ieval q50 q54)) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Prop) ()
            (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i)))) := (Transfer.rep_truthData (q77 ∈ ieval q50 q54) _ q96 :);
          have q98 : (Transfer.Prog.Models q78.stage (Γ := (_ : (_ : PUnit.{1}) × Type) × Prop) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData (q77 ∈ ieval q50 q54))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => Type) () ℝ) (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) _ (truthData (q77 ∈ ieval q50 q54)) _ (fun
          (i : ShelfModel.Sample) => q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i)) q83 q97 :); have q99 : (@Rep q78.stage (fixed ℝ) (fun x => ℝ) (std 1) (fun x => 1)) := (@Transfer.tr_std q78.stage ℝ (OfNat.ofNat (nat_lit 1)) :);
          have q100 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (fixed ℝ) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData
            (q77 ∈ ieval q50 q54))) (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun
            (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit ℝ) (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i))) (OfNat.ofNat
            (nat_lit 1))) := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
          (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData (q77 ∈ ieval q50 q54))) (OfNat.ofNat (nat_lit 1))
          (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit ℝ) (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i))) (fun
          (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) q98 q99 :); have q102 : (Transfer.Prog.Models q78.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty
                                                                            (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (OfNat.ofNat (nat_lit 1))) := (Transfer.Prog.models_push _
          (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) (@Transfer.Prog.models_empty q78.stage) q99 :);
          have q103 : (Transfer.Prog.Models q78.stage (Γ := (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) × ρ.fst (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) =>
            Type)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun
            (x : PUnit.{1}) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
            (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData (q77 ∈ ieval q50 q54))) (OfNat.ofNat
            (nat_lit 1))) (-OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) =>
            Type)) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd
            (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Prop).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × Type) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit ℝ) (q52 (q55.run (q78.run i)) (q56 (q78.run i)) (q79 i))) (OfNat.ofNat (nat_lit 1))) (-OfNat.ofNat
            (nat_lit 1))) := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) => ρ.1.1.2) (fixed ℝ) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.1.2) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (fixed Prop)
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (truthData (q77 ∈ ieval q50 q54))) (OfNat.ofNat (nat_lit 1))) (-OfNat.ofNat (nat_lit 1)) (fun
          (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) => ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit ℝ) (q52 (q55.run
          (q78.run i)) (q56 (q78.run i)) (q79 i))) (OfNat.ofNat (nat_lit 1))) (fun (i : ShelfModel.Sample) => -OfNat.ofNat (nat_lit 1)) q100 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q102) :);
          have q104 : (@Rep q78.stage (fixed ℝ) (fun (i : ShelfModel.Sample) => (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop)
            (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.1.2) (if q77 ∈ ieval q50 q54 then 1 else -1) (fun (i : ShelfModel.Sample) => @ite ((@Sigma.mk (@Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg
            (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.1.2)
            ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.1.2) _ ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type)
            (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg
            (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).1.2)
            ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) ρ)) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) ρ))) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne))) (@Neg.neg (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun
            (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instNeg (@OfNat.ofNat
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) =>
            @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real)
            (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
            Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) (nat_lit 1)
            (@One.toOfNat1 (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.fst (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk (@Sigma
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) => Prop) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) ρ)) (@Sigma.mk
            (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))) (@OfNat.ofNat (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun
            (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) (nat_lit 1) (@One.toOfNat1
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) =>
            Type) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Real) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q10) q44) q51) q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q56 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q5) q10) q44) q51) q55) q78 i)) (q79 i))))) Real.instOne)))))) Real.instOne)))).2))) := (Transfer.rep_rewrite _ _ _ q81 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q103) :); (q104 :) :);
          have q106 : (Rep q55.stage (I := Arr I (std ℝ)) (α := fun (i : ShelfModel.Sample) => q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))) → ℝ) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun
            (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) fun (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) => if q52 (q55.run i)
            (q56 i) i_1 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) := (opackOn_rep _ _ (fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) _ _ (fun
          (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) => if q52 (q55.run i) (q56 i) i_1 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q5) q10) q44) q51) q55) (@Transfer.tr_std q55.stage Type ℝ) q105 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) :);
          have q107 : (@Transfer.Prog.Models q55.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.snd) × (ρ.fst.snd → ℝ)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.snd) (fun ρ => ρ.fst.snd → ℝ) (Arr I (fixed ℝ))
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.snd) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I))) (opackOn
            (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => if i ∈ ieval q50 q54 then 1 else -1)) (fun (i : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.snd) (fun ρ => ρ.fst.snd → ℝ)
            (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.snd) (⟨PUnit.unit, q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))⟩) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2
            (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1))) := (Transfer.Prog.models_push _ (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat
          (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) => if q52 (q55.run i) (q56 i) i_1 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
          (nat_lit 1)) q76 q106 :); have q108 : (@Transfer.Prog.Models q55.stage ((_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (hsum fun i => if i ∈ ieval q50 q54 then 1 else -1)) (fun
                                      (i : ShelfModel.Sample) => @Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run
                                      (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i)
                                      (q56 i) i_1 then 1 else -1)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat
          (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))
          (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1))
          (@Transfer.Prog.models_empty q55.stage) (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q107) :);
          have q109 : (Transfer.Prog.Models q55.stage (Γ := (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type)
            (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (std ℝ)) g) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run i)))))) ℝ) (q11 (q44.run (q51.run (q55.run i))))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T
          (fixed ℝ)) _ g _ (fun (i : ShelfModel.Sample) => q11 (q44.run (q51.run (q55.run i)))) (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ T _ _ (@Transfer.Prog.models_empty q55.stage)
          (@Rep.reidx _ _ _ T _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q44) q51) q55)) (@Transfer.tr_std q55.stage Type ℝ)) (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q11 q12 q44) q51) q55) :);
          have q110 : (Transfer.Prog.Models q55.stage (Γ := (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) T
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)) (Arr T (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (x : (_ : PUnit.{1}) × Type) => Type) (fixed Type) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty T) (std ℝ)) g) q54) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
            (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run i)))))) ℝ) (q11 (q44.run (q51.run (q55.run i))))) (q56 i)) := (Transfer.Prog.models_push _ (fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T _ q54 _ q56 q109 q57 :);
          have q111 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (fixed ℝ))
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T)
            (fixed ℝ)) g) q54) (fixed ℝ)) := (@ieval._proof_1 T (fixed ℝ) g q54 :); have q112 : (Rep q55.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
                                                                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                      (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
                                                                                      (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run i)))))) ℝ) (q11 (q44.run (q51.run (q55.run i))))) (q56 i)).1.1.2) (Transfer.Prog.read
                                                                                      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun
                                                                                      (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
                                                                                      (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) T
                                                                                      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr T (fixed ℝ))
                                                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
                                                                                      (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (fixed ℝ)) g) q54) (fixed ℝ) q111) fun (i : ShelfModel.Sample) => (Sigma.mk
                                                                                      (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run i)))))) ℝ) (q11
                                                                                      (q44.run (q51.run (q55.run i))))) (q56 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                                                                      (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun
                                                                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk
                                                                                      (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                                                                      Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
                                                                                      (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
                                                                                      (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q7 (q10.run (q44.run (q51.run (q55.run i)))))) ℝ) (q11
                                                                                      (q44.run (q51.run (q55.run i))))) (q56 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 T (fixed ℝ) g q54) _ q110 :);
          have q113 : (@Transfer.Prog.Models q55.stage ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (hsum fun i =>
            if i ∈ ieval q50 q54 then 1 else -1)) (ieval g q54)) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run
            (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run
            (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1))) (q11 (q44.run (q51.run (q55.run i))) (q56 i)))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (ieval g q54) _
          (fun (i : ShelfModel.Sample) => q11 (q44.run (q51.run (q55.run i))) (q56 i)) q108 q112 :); have q114 : (@Transfer.Prog.Models q55.stage ((_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty
                                                                                                       ((hsum fun i => if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54)) (fun (i : ShelfModel.Sample) => @Sigma.mk (PUnit.{1}) (fun ρ => ℝ)
                                                                                                       () (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run
                                                                                                       (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run
                                                                                                       (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run
                                                                                                       (q55.run i))) (q56 i))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ ((hsum (I := I) fun
          (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54) _ (fun (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run
          (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run
          (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i))) (@Transfer.Prog.models_empty q55.stage) (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q113) :);
          have q115 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => |ρ.snd (β := fun (x : PUnit.{1}) => ℝ)|) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty ((hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g q54)) (fixed ℝ)) := (Transfer.doneClose _ _ q64 :);
          have q116 : (@Rep q55.stage (fixed ℝ) (fun x => ℝ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => |ρ.snd|) (Transfer.Prog.push PUnit.{1} (fun x => ℝ) (fixed ℝ) Transfer.Prog.empty ((hsum fun i =>
            if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54)) (fixed ℝ) q115) (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@Sigma.snd (PUnit.{1}) (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2
            (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run
            (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i))))))) := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q64) _ q114 :); have q117 : (@Rep q55.stage (fixed ℝ) (fun x => ℝ) (|(hsum fun i => if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54|) (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@Sigma.snd (PUnit.{1})
                                                    (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run
                                                    (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))))))
                                                    (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i))))))) := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q116 :);
          have q118 : (@Transfer.Prog.Models q55.stage ((_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty |(hsum fun i => if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54|) (fun
            (i : ShelfModel.Sample) => @Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run
            (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11
            (q44.run (q51.run (q55.run i))) (q56 i)))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (|(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval q50 q54 then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
          (nat_lit 1)) - ieval g q54|) _ (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run
          (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11
          (q44.run (q51.run (q55.run i))) (q56 i)))) (@Transfer.Prog.models_empty q55.stage) q117 :);
          have q119 : (Rep q55.stage (I := fixed ℝ) (α := fun (x : ShelfModel.Sample) => ℝ) (std (Nat.cast (nat_lit 2))) fun (x : ShelfModel.Sample) => Nat.cast (nat_lit 2)) := (@Transfer.tr_std q55.stage ℝ (Nat.cast (nat_lit 2)) :);
          have q121 : (@Transfer.Prog.Models q55.stage ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty |(hsum fun i =>
            if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54|) 2) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2
            (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run
            (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i))))) (Nat.cast 2))) := (Transfer.Prog.models_push _ (fun
          (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (OfNat.ofNat (nat_lit 2)) _ (fun (i : ShelfModel.Sample) => Nat.cast (nat_lit 2)) q118 q119 :);
          have q122 : (@Transfer.Tr q55.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
            (fixed ℝ) Transfer.Prog.empty |(hsum fun i => if i ∈ ieval q50 q54 then 1 else -1) - ieval g q54|) 2)) (fun (i : ShelfModel.Sample) => @LE.le ℝ _ (@Sigma.snd (PUnit.{1}) (fun ρ => ℝ) (@Sigma.fst ((_ : PUnit.{1}) × ℝ) (fun ρ =>
            ℝ) (@Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) () (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run
            (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i)
            (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i))))) (Nat.cast 2)))) (@Sigma.snd ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (@Sigma.mk (PUnit.{1}) (fun ρ => ℝ) ()
            (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run
            (q51.run (q55.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run (q51.run (q55.run i))))))))) (fun i_1 => if q52 (q55.run i) (q56 i) i_1 then 1 else -1)) (q11 (q44.run (q51.run (q55.run i))) (q56 i)))))
            (Nat.cast 2))))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => LE.le (α := ℝ) ρ.1.2 ρ.2) _ _ q121 :); (q122 :) :);
          have q124 : (@Transfer.Tr q51.stage (∀ (x : NSA.Obj.El T), |(hsum fun i => if i ∈ ieval q50 x then 1 else -1) - ieval g x| ≤ 2) (fun (i : ShelfModel.Sample) => ∀ (y : q7 (q10.run (q44.run (q51.run i)))), @LE.le ℝ _ (@abs ℝ _ _
            (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run i))))) (Fintype.ofFinite (q2
            (q5.run (q10.run (q44.run (q51.run i)))))))) (fun i_1 => if q52 i y i_1 then 1 else -1)) (q11 (q44.run (q51.run i)) y))) (Nat.cast 2))) := (Transfer.tr_all _ _ (fun (t : NSA.Obj.El T) => |(hsum (I := I) fun (i : NSA.Obj.El I) =>
          if i ∈ ieval q50 t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2)) (fun (i : ShelfModel.Sample) => fun (t : q7 (q10.run (q44.run (q51.run i)))) => @LE.le ℝ _ (@abs ℝ _ _
          (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run (q51.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q44.run (q51.run i))))) (Fintype.ofFinite (q2
          (q5.run (q10.run (q44.run (q51.run i)))))))) (fun i_1 => if q52 i t i_1 then 1 else -1)) (q11 (q44.run (q51.run i)) t))) (Nat.cast 2)) (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q44) q51) q123 :); (q124 :) :);
          have q126 : (@Transfer.Tr q44.stage (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
            (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2)) (fun (i : ShelfModel.Sample) => @Exists (q7 (q10.run (q44.run i)) → q2 (q5.run (q10.run (q44.run i))) → Prop) (fun (y : q7 (q10.run (q44.run i)) → q2 (q5.run (q10.run
            (q44.run i))) → Prop) => ∀ (t : q7 (q10.run (q44.run i))), @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run i)))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run i)))) (@Finset.univ (q2
            (q5.run (q10.run (q44.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run i))))))) (fun i => if y t i then 1 else -1)) (q11 (q44.run i) t))) (Nat.cast 2)))) := (Transfer.tr_ex (Arr T (IPred I)) _ (fun (p : NSA.Obj.El
          (Arr T (IPred I))) => ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval p t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2)) (fun
          (i : ShelfModel.Sample) => fun (p : q7 (q10.run (q44.run i)) → q2 (q5.run (q10.run (q44.run i))) → Prop) => ∀ (t : q7 (q10.run (q44.run i))), @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run
          (q44.run i)))) (@FMeasure.count (q2 (q5.run (q10.run (q44.run i)))) (@Finset.univ (q2 (q5.run (q10.run (q44.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run i))))))) (fun i => if p t i then 1 else -1)) (q11
          (q44.run i) t))) (Nat.cast 2)) q49 q125 :); have q128 : (∀ (q127 : ShelfModel.Sample), @Exists (q7 (q10.run (q44.run q127)) → q2 (q5.run (q10.run (q44.run q127))) → Prop) (fun (p : q7 (q10.run (q44.run q127)) → q2 (q5.run (q10.run
                                                        (q44.run q127))) → Prop) => ∀ (t : q7 (q10.run (q44.run q127))), @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (@FMeasure.eval (q2 (q5.run (q10.run (q44.run q127)))) (@FMeasure.count (q2
                                                        (q5.run (q10.run (q44.run q127)))) (@Finset.univ (q2 (q5.run (q10.run (q44.run q127)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q44.run q127))))))) (fun i => if p t i then 1 else -1))
                                                        (q11 (q44.run q127) t))) (Nat.cast 2))) := (fun (q127 : ShelfModel.Sample) => q0 (q6 (q10.run (q44.run q127))) _ (q45 q127) :);
          have q129 : (Transfer.Need q44.stage ShelfModel.Stage.first (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
            (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q126 q128) :); (q129 :) :); (Transfer.dischargeProof _ _ _ b _ q43 q130 :) :);
          have q132 : (Transfer.Need q5.stage ShelfModel.Stage.first (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
            (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (Transfer.discharge _ _ (Arr T (fixed ℝ)) _ _ q9 q131 :); (q132 :) :);
          have q134 : (Transfer.Need q5.stage (Transfer.charge ShelfModel.Stage.first (std Type) T) (∃ (x : NSA.Obj.El (Arr T (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat
            (nat_lit 1) else -OfNat.ofNat (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q133 :); (q134 :) :);
          (Transfer.dischargeProof _ _ _ hi _ q4 q135 :) :); have q137 : (Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std Type) T) (std Type) I) (∃ (x : NSA.Obj.El (Arr T
                                                               (IPred I))), ∀ (t : NSA.Obj.El T), |(hsum (I := I) fun (i : NSA.Obj.El I) => if i ∈ ieval x t then OfNat.ofNat (nat_lit 1) else -OfNat.ofNat
                                                               (nat_lit 1)) - ieval g t| ≤ OfNat.ofNat (nat_lit 2))) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :); (q137 :)
        exact Transfer.doneClose _ _ q138); rename_i qc1 qc0; clear I qc1 T signs qc0 x hx h hi g hg b; intro I hi T g b)
    let := Fintype.ofFinite I
    choose p hp using fun t => signs₀ (g t) (b t)
    exact ⟨p,fun t => by simpa [FMeasure.eval_count] using hp t⟩
  refine ⟨p,fun t => ?_⟩
  have ap := Scale.sum_approx
    (f := fun i => if i ∈ p t then (1:z.G.R) else -1)
    (g := fun i => if i ∈ p t then 1 else -1)
    (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (ieval p t) J) ‹Plot x›)) (legal_auto 1 J) (legal_auto (-1) J)) (
                fun i => by split <;> (first
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _ _ _
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 1 (@Scale.R.val z.G 1)
                                          have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q8
                                          have q10 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q5 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                          have q11 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                          have q12 := Tropic.X.D.good _ _ q6 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4)) q11
                                          have q13 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                          have q14 := Tropic.X.NF.sub _ _ _ q6 _ _ _ (Tropic.Op.subRow q4 q5 q5) (Tropic.X.NF.one q4) (Tropic.X.NF.one q4) q13
                                          have q15 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1)
                                            (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                          have q16 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q15
                                          have q17 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
                                          have q18 := Tropic.X.D.good _ _ (Tropic.Step.zero q4) _ _ _ q16 q17
                                          have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                          have q20 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (Tropic.X.D.negate _ _ _ _ _ q18 q19) rfl q19
                                          have q21 := Tropic.X.D.good _ _ q6 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4)) q20
                                          have q22 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q21 q19) q14 q19
                                          have q23 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q12 q14) q22
                                          have q25 := fun (q1 : @Not (@AlmostEq (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v z.G) 1 (@Scale.R.val z.G 1))) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => q1 (@Iff.mpr _ _
                                            (@Iff.refl _) q2) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q10 q23 :)
                                          exact Classical.byContradiction q25)
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _ _ _
                                          let q2 : (NSA.Obj.El (fixed ℝ)) := -1
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G (-1))
                                          have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q9
                                          have q11 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          let q12 := Tropic.Step.zero q5
                                          have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
                                          have q14 := Tropic.X.D.good _ _ q7 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Eq.refl (Hy ℝ) q12) q13
                                          have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q16 := Tropic.X.NF.sub _ q12 _ q2 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q6) rfl (Tropic.X.NF.one q5) q15
                                          have q17 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                          have q18 := Tropic.X.NF.sub q5 q2 q2 q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                            (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (Tropic.Op.subRow q5 q2 q2) q16 q16 q17
                                          have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1)
                                            (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                          have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 (Ej 0)) q19
                                          have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 0))) (Tropic.Op.leSub q5 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
                                          have q22 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                          have q23 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q20 q21) q22
                                          have q24 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q23 rfl q22
                                          have q25 := Tropic.X.D.good _ _ q7 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Eq.refl (Hy ℝ) q12) q24
                                          have q26 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q25 q22) q18 q22
                                          have q27 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q14 q18) q26
                                          have q29 := fun (q1 : @Not (@AlmostEq (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v z.G) q2 (@Scale.R.val z.G (-1)))) => have q8 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q7) => q1 (@Iff.mpr _ _
                                            (@Iff.refl _) q3) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q11 q27 :)
                                          exact Classical.byContradiction q29)))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 : (Scale.R z.G) := Scale.sum fun i => if i ∈ ieval p t then 1 else -1
   let q3 := q2 - x t
   let q4 := |q3|
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 50) q9) (@Iff.refl _) q6
   have q11 := Tropic.Step.cmp_link q8 (Scale.v z.G) (Ej 50) q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q12 := hsum fun i => if i ∈ ieval p t then 1 else -1
   let q13 := Scale.R.val q2
   let q14 := q12 - q13
   let q15 := |Scale.R.val q3|
   let q16 := Tropic.Op.sub q8 q15 2
   let q17 := ieval g t - Scale.R.val (x t)
   have q18 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 50) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h => q16) fun h => q17)) }) 0 q9 7 rfl rfl
   have q19 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 50) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h => q16) fun h => q17)) }) 1 (Ej 50) 7 rfl rfl
   have q20 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Ej 0) (Scale.v z.G))
   have q21 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q18 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q20)
   have q22 := Tropic.checked q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 50) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h => q16) fun h => q17)) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q10 q11 _ q21 q22
   have q24 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v z.G) q9 q17) (@Iff.refl _) (hg t)
   let q26 := Tropic.Step.zero q8
   let q27 := q13 - Scale.R.val (x t)
   have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q28 q29
   have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q13 (Scale.R.val (x t))) (Tropic.X.NF.atom q8 q13) (Tropic.X.NF.atom q8 (Scale.R.val (x t))) q30
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q32 q34 q33
   have q36 := Tropic.X.NF.sub _ q26 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q27) (@Eq.refl (Hy ℝ) q26) q31 q35
   let q37 := Tropic.Op.neg q8 q27
   have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q38 q39
   have q41 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q28 q40 q39
   have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q37) (Tropic.X.NF.atom q8 q15) q36 q41
   have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q34 q39
   have q45 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q32 q44 q39
   have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q27) (Tropic.X.NF.atom q8 q15) q31 q45
   have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q34 q48 q33
   have q50 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q32 q49 q33
   let q53 := Scale.R.val q4
   let q56 := Tropic.Step.two q8
   have q58 := Tropic.X.G.multiple _ _ q9 _ _ (Tropic.X.G.one q8 XRTrop.arch) (Tropic.Op.castRow q8 2)
   have q59 := Tropic.X.G.sub _ _ q15 _ _ (XRTrop.val z.G q4) (XRTrop.up z.G _ q58) (Tropic.Op.subRow q8 q15 2)
   have q60 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 50) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h => q16) fun h => q17)) }) 3 q16 7 rfl rfl
   have q62 := Tropic.Mag.rightMark q8 (Tropic.Mag.join q8 (Ej 0) (Scale.v z.G)) (Ej 0) (Scale.v z.G) q20
   let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q69 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q34 q69
   have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q12 q13) (Tropic.X.NF.atom q8 q12) (Tropic.X.NF.atom q8 q13) q70
   have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q74 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q38 q73
   have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q72 q74 q75
   have q78 := Tropic.Op.subRow q8 (|q12 - ieval g t|) (q12 - ieval g t)
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q79 q69
   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q12 (ieval g t)) (Tropic.X.NF.atom q8 q12) (Tropic.X.NF.atom q8 (ieval g t)) q80
   have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q83 q84
   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q82 q85 q86
   have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ q78 (Tropic.X.NF.atom q8 (|q12 - ieval g t|)) q81 q87
   have q89 := Tropic.X.D.good _ true q16 false _ _ q88 (@Tropic.Op.maxX q8 _ _)
   have q90 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q90 rfl
   have q92 := Tropic.X.NF.scale q8 q9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q91
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q94 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q93 q86
   have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|q12 - ieval g t|) 2) (Tropic.X.NF.atom q8 (|q12 - ieval g t|)) q92 q94
   have q96 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 |q12 - ieval g t| 2)) (@Tropic.Op.leSub q8 _ _) (hp t)
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q93 q97 q33
   have q99 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q95 q96) q98
   let q105 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q106 := Tropic.Op.subRow q8 (ieval g t) (Scale.R.val (x t))
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q28 q107
   have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ q106 (Tropic.X.NF.atom q8 (ieval g t)) (Tropic.X.NF.atom q8 (Scale.R.val (x t))) q108
   have q110 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q28 q83 q33
   have q112 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q112 q113 q114
   have q116 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q97 q83 q33
   have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q116 q117 q118
   have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q122 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q28 q121
   have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q122 q123 q121
   have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q124 q125
   have q127 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q93 q39
   have q128 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 2) (Tropic.X.NF.atom q8 q15) q92 q127
   have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q129 q130 q33
   have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q38 q48 q33
   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q28 q136 q33
   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q123 q34 q33
   have q146 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q147 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q34 q73
   have q148 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q146 q147 q148
   have q150 := Tropic.Op.subRow q8 (|q12 - ieval g t|) (Tropic.Op.neg q8 (q12 - ieval g t))
   have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q82 q83 q33
   have q152 := Tropic.X.NF.sub _ q26 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 (q12 - ieval g t)) (@Eq.refl (Hy ℝ) q26) q81 q151
   have q153 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q79 q84
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q123 q153 q86
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ q150 (Tropic.X.NF.atom q8 (|q12 - ieval g t|)) q152 q154
   have q156 := Tropic.Op.maxY q8 (q12 - ieval g t) (Tropic.Op.neg q8 (q12 - ieval g t))
   have q157 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|q12 - ieval g t|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (ieval g t) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q157 q158 q159
   have q162 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q97 q79 q33
   have q164 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (x t)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q162 q163 q164
   have q167 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q32 q121
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q167 q82 q121
   have q169 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q168 q125
   have q176 := fun (q1 : ¬q4 ≤ 2) => have q55 := (fun (q52 : Tropic.Good q8 false false q16) => have q54 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q53 (@Scale.R.val z.G 2)) (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q15 2)
     (Tropic.Step.of_zero _ _ true q52) :); (q1 (Iff.mpr (@RTrop.le z.G q4 2) q54) :) :); have q61 := (Tropic.X.G.lower _ _ _ q59 rfl q55 :); have q63 := (Tropic.Mag.weak q8
     ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 50) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h => q16) fun h => q17)) }) (Tropic.Mag.join q8 (Ej 0) (Scale.v z.G)) (Scale.v z.G) q9
     (Tropic.Pack.spot (Nat.pow 7 0)) q18 q16 (Tropic.Pack.spot (Nat.pow 7 3)) q60 q61 q11 q62 :); have q67 := (fun (q51 : Tropic.Promo q8 false q16 q14) => have q57 := (Tropic.Step.cmp_link _ q56 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q51) q55 :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.weak q8 _ _ q56 q16 _ q60 q14 _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q55
     (@Tropic.Mag.twoMark q8 _)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _) ap) q57 _ q64 (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q23 q65) :) :); have q104 := (fun (q100 : Tropic.Promo q8 true q16 q17) => have q101 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) q55 :);
     have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q17 7 rfl rfl) _ _ q18 q24 q101 _ (@Tropic.Mag.plus q8 _ _ _ q63 _ (@Tropic.Mag.weak q8 _ _ q56 q16 _ q60 q17 _ (@Tropic.spot_intro q8 _ 4 q17 7 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q100) q55 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q102) :) :); have q111 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q8 q16 true q17 q105 q109 q104) q110 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ q89 (Tropic.X.D.plus _ _ _ _ _ _ q99 q111 q115) q119 :); have q134 := (fun (q43 : Tropic.Good q8 false false
     (Tropic.Op.sub q8 q15 q27)) => have q47 := (Tropic.X.D.good _ _ q16 _ _ _ q46 (Tropic.Step.of_zero _ _ true q43) :); have q77 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q47 q50)
     (Tropic.X.D.lack q8 q16 false q14 q68 q71 q67) q76 :); have q132 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q120 q126) q128 q131 :); have q133 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q53
     (@Scale.R.val z.G 2)) (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q15 2) q132 :); (q1 (Iff.mpr (@RTrop.le z.G q4 2) q133) :) :); have q135 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q15 q37) true
     (Tropic.Op.maxComp q8 q27 q37 q134) :); have q138 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q42 q135) q137 :); have q143 := (fun (q139 : Tropic.Promo q8 true q16 q14) => have q140 := (Tropic.Step.cmp_link _ q56 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q139) q55 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _) ap) q140 _ (@Tropic.Mag.plus q8 _ _ _ q63 _
     (@Tropic.Mag.weak q8 _ _ q56 q16 _ q60 q14 _ (@Tropic.spot_intro q8 _ 2 q14 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) q55 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q23 q141) :) :); have q145 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q71 q143) q144 :); have q172 := (fun (q25 : ¬Tropic.Promo q8 false q16 q17) =>
     have q161 := (Tropic.X.D.plus _ _ _ _ _ _ q99 (Tropic.X.D.lack _ _ _ _ _ q109 q25) q160 :); have q166 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ true q16 false _ _ q155 q156) q161 q165 :);
     have q170 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q138 q145 q149) q166 q169 :); have q171 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q53 (@Scale.R.val z.G 2)) (Tropic.Good q8 true true q16)
     (Tropic.Op.leSub q8 q15 2) (Tropic.X.D.doneNeg _ _ _ _ _ q170 q128 q131) :); (q1 (Iff.mpr (@RTrop.le z.G q4 2) q171) :) :); have q173 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q172) :);
     have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q17 7 rfl rfl) _ _ q18 q24 (Tropic.Step.cmp_link _ q56 _ _ q173 q55) _ (@Tropic.Mag.plus q8 _ _ _ q63 _ (@Tropic.Mag.weak q8 _ _ q56 q16 _ q60 q17 _
     (@Tropic.spot_intro q8 _ 4 q17 7 rfl rfl) q173 q55 (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q174) :)
   exact Classical.byContradiction q176)

/-- Single-slot noises (top/bottom) charge any desired signed rate
  in range, with rounding. -/
theorem unary_offer [Testable T] (u : α → p.V.Sub)
    (x : T → z.G.R) (hx : Legal x) (h : ∀ t, |x t| < z.G.res (hcard I)) :
    ∃ s : T → z.G.R, Legal s ∧ (∀ t, |s t - x t| ≤ 2) ∧
      Offer p.pool ((p.MoldV u).pow I) (fun t a => s t * (u a).dim) := by
  obtain ⟨q,hq⟩ := signs x hx h
  let d (t : T) (i : I) : Σ U : p.V.Sub, Shade p.pool U :=
    if i ∈ q t then ⟨_,p.canvas.2⟩ else ⟨_,p.canvas.1⟩
  have hd : Legal d := by unfold d; exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El T) (β := fun i x => NSA.Obj.El I → (U : Obj.Sub p.V) × Shade p.pool U) fun J r x a => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x =>
                            (U : Obj.Sub p.V) × Shade p.pool U) fun J_1 r x_1 a => plot_ite (α := fun i => (U : Obj.Sub p.V) × Shade p.pool U) (c := fun i => x_1 i ∈ ieval q (x (ieval r i))) (Plot.app (α := fun i => Hy Prop)
                            (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J_1) (x := fun i => ieval (ieval q (x (ieval r i))) (x_1 i)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El (fixed Prop))
                            (f := fun i => ieval (ieval q (x (ieval r i)))) (Plot.app (α := fun i => NSA.Obj.El (I ⟶ᵢ fixed Prop)) (β := fun i x => NSA.Obj.El I → NSA.Obj.El (fixed Prop)) (Plot.app (α := fun i => Obj) (β := fun i x =>
                            NSA.Obj.El (I ⟶ᵢ x) → NSA.Obj.El I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_1) (legal_auto I J_1))
                            (legal_auto (fixed Prop) J_1)) (x := fun i => ieval q (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El T) (β := fun i x => NSA.Obj.El (IPred I)) (legal_ieval_const q J_1) (x := fun i => x (ieval r i))
                            (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El T) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El T) ‹Plot (α := fun i => NSA.Obj.El T)
                            (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El I)
                            (S := internalSpace Dyn) x_1›)) (legal_auto (Sigma.mk (β := fun U => Shade p.pool U) ⊥ (canvas p).2) J_1) (legal_auto (Sigma.mk (β := fun U => Shade p.pool U) ⊤ (canvas p).1) J_1)
  refine ⟨_,?_,hq,fun t => Sub.pi (fun i => (d t i).1),
    fun t => Shade.pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (MoldV p u).carrier J) (hT := by exact fun I_1 => plot_fun fun J r x a => plot_sigma_fst (Plot.app (Plot.app (hd J) (legal_auto t J)) ‹Plot x›))
      (hd := by exact fun I_1 => plot_fun fun J r x a => plot_sigma_snd (Plot.app (Plot.app (hd J) (legal_auto t J)) ‹Plot x›)) (fun i => (d t i).2),
    fun t => Scale.sum (fun i => (d t i).1.dim),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a =>
                                                     legal_auto (MoldV p u).carrier J_1)) (plot_fun fun J_1 r x_1 a => plot_sigma_fst (Plot.app (Plot.app (hd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                     (plot_id J_1)))) ‹Plot x_1›)), by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Shade.legal_pi J)
                                                                                         (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a => legal_auto (MoldV p u).carrier J_1)) (plot_fun
                                                                                         fun J_1 r x_1 a => plot_sigma_fst (Plot.app (Plot.app (hd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                                                         (plot_id J_1)))) ‹Plot x_1›))) (plot_fun fun J_1 r x_1 a => plot_sigma_snd (Plot.app (Plot.app (hd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                                         (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (plot_proof fun i I_2 => plot_fun fun J r x a => legal_auto (MoldV p u).carrier J))
                                                                                         (plot_proof fun i I_2 => plot_fun fun J r x_1 a => plot_sigma_fst (Plot.app (Plot.app (hd J) (legal_auto (x i) J)) ‹Plot x_1›))) (plot_proof
                                                                                         fun i I_2 => plot_fun fun J r x_1 a => plot_sigma_snd (Plot.app (Plot.app (hd J) (legal_auto
                                                                                         (x i) J)) ‹Plot x_1›)),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto I J)) (plot_proof
                                                                                                                     fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto p.V J_1))
                                                                                                                     (plot_sigma_fst (Plot.app (Plot.app (hd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                                                                                     (plot_id J_1)))) ‹Plot x_1›))),fun t a => ?_⟩
  · exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.app (legal_ieval_const q J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›))
    (legal_auto 1 J_1) (legal_auto (-1) J_1))
  change ((u a).pow I).travel _ = _
  dsimp only
  rw [travel_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto p.V J) (hu := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto (u a) J) (hv := by exact fun I_1 => plot_fun fun J r x a => plot_sigma_fst (Plot.app
    (Plot.app (hd J) (legal_auto t J)) ‹Plot x›)) (fun _ => u a) (fun i => (d t i).1),
    mul_comm,←Scale.sum_mul _ (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (ieval q t) J) ‹Plot x›)) (legal_auto 1 J) (legal_auto (-1) J)),←Scale.sum_add
      (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Sub.dim (u a)) J)) (plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (ieval q t) J) ‹Plot x›)) (legal_auto 1 J)
      (legal_auto (-1) J))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto p.V J)) (plot_sigma_fst (Plot.app (Plot.app (hd J) (legal_auto t J)) ‹Plot x›)))]
  congr 1
  funext i
  unfold d; split <;> simp
  ring
