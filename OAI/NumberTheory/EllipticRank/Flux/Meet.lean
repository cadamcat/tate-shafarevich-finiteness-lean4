-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Unwrap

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

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

theorem release_mono : Monotone (b.release (I := I)) :=
  fun _ _ h => Sector.openAt_mono (b.reveal_le_iff.mpr h)

theorem shell (U : (b.tray.pow I).Sub) :
    b.Codes (b.wrap (b.release U)) (b.release U) := by
  have g : b.reveal (b.wrap (b.release U)) =
      b.reveal ⊥ ⊔ (b.reveal ⊤ ⊓ (b.release U).envelope) :=
    Viewlift.up_down ..
  have hi := b.release_mono (le_top (a := U))
  have lo := b.release_mono (bot_le (a := U))
  rw [b.codes_top.release] at hi
  rw [b.codes_bot.release] at lo
  rwa [reveal_bot,reveal_top,inf_eq_right.mpr (Sector.envelope_le_iff.mpr hi),
    sup_eq_right.mpr (Sector.envelope_le_iff.mpr lo)] at g

/-- Coding cuts closed under meet (least enclosing pair). -/
theorem codes_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Codes (v i) (b.release (v i))) (l : Legal v) :
    b.Codes (Sub.meet v) (b.release (Sub.meet v)) := by
  have k := b.shell (Sub.meet v)
  have e : b.wrap (b.release (Sub.meet v)) = Sub.meet v := by
    refine le_antisymm (Sub.le_meet (hU := by exact fun I => l I) (fun i => (k.le_iff (h i)).mpr
      (b.release_mono (Sub.meet_le v i)))) ?_
    rw [← b.reveal_le_iff,k]
    exact Sector.sub_envelope _
  rwa [e] at k

variable [compileScale.Small I] [compileScale.Small J]

/-- Tightness by telescoping slack: meeting with tight pair
  can't increase slack significantly. -/
theorem valid_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Valid (v i)) (l : Legal v) : b.Valid (Sub.meet v) := by
  classical
  let cut (p : IPred J) := ⋀ₕ i, if i ∈ p then v i else ⊤
  have lc : Legal cut := by unfold cut; exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet J_1) (legal_auto J J_1)) (plot_proof fun i => ‹Scale.Small z.G J›)) (legal_auto (pow (tray b) I) J_1))
                              (plot_fun fun J_2 r x_1 a => plot_ite (Plot.app (legal_truth J_2) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto J J_2)) (legal_auto (fixed Prop) J_2)) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)) (Plot.app (l J_2) ‹Plot x_1›) (legal_auto ⊤ J_2))
  have test (p U) : U ≤ cut p ↔ ∀ i ∈ p, U ≤ v i := by
    unfold cut; rw [Sub.le_meet_iff (hU := by exact fun I_1 => plot_fun fun J_1 r x a => plot_ite (Plot.app (legal_truth J_1) (Plot.app (legal_ieval_const p J_1) ‹Plot x›)) (Plot.app (l J_1) ‹Plot x›) (legal_auto ⊤ J_1))]
    exact forall_congr' (fun i => by by_cases hi : i ∈ p <;> simp [hi])
  have codes p : b.Codes (cut p) (b.release (cut p)) := by
    apply b.codes_meet (l := by exact fun I_1 => plot_fun fun J_1 r x a => plot_ite (Plot.app (legal_truth J_1) (Plot.app (legal_ieval_const p J_1) a :) :) (Plot.app (l J_1) a :) (legal_auto ⊤ J_1))
    intro i
    split
    · exact (h i).1
    · rw [b.codes_top.release]; exact b.codes_top
  have t := ipred_telescope_thru (hμ := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (legal_slack b J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small z.G I›)) (Plot.app (Plot.app (Plot.app
    (legal_release b J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small z.G I›)) (Plot.app (lc J_1) ‹Plot x›))) (
                                  show compileScale ≤ z.G by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _ _ _ _
                                                              have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                              have q6 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                              have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 0
                                                                (Tropic.Step.one q4) 5 rfl rfl
                                                              have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 1
                                                                (Scale.v compileScale) 5 rfl rfl
                                                              have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v z.G) (Ej 5))
                                                              have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) })
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                              have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
                                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                              have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                              have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 2
                                                                (Ej 50) 5 rfl rfl
                                                              have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) })
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                              have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                              have q21 := fun (q1 : ¬compileScale ≤ z.G) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Scale.v compileScale) (Tropic.Step.one q4) q1 :);
                                                                have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 5)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                              exact Classical.byContradiction q21))
    (fun p => b.slack (b.release (cut p)))
    (fun p i _ => by
      have e : cut (IPred.plus i p) = cut p ⊓ v i := by
        apply eq_of_forall_le_iff
        intro
        simp [test,or_imp,forall_and]
        exact and_comm
      rw [e, ((codes p).inf (h i).1).release]
      have c := (h i).2.2.2
      unfold Crisp at c
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 _ qi4 _ _
       let q2 := Scale.v compileScale
       have q3 := Input.instLightGMarks z
       let q4 := release b (cut p)
       let q5 := release b (v i)
       let q6 := slack b (q4 ⊓ q5)
       let q7 := Scale.R.val q6
       let q8 := Scale.R.val (slack b q4)
       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
       let q12 := Tropic.Step.two q11
       let q13 := q7 - q8
       let q14 := max q13 0
       let q15 := slack b (q4 ⊔ q5)
       let q16 := Scale.R.val q15
       let q17 := 0 - q16
       let q18 := max q17 0
       let q20 := Tropic.Step.zero q11
       let q21 := Tropic.Op.sub q11 q14 q20
       let q23 := Tropic.Step.one q11
       have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
       have q26 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) (Ej 5) q23) (@Iff.refl _) q25
       have q27 := Tropic.Step.cmp_link q11 q2 (Ej 5) q23 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26)
       let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q28
       have q30 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q29
       have q31 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q14 q20) (Tropic.X.NF.atom q11 q14) (@Eq.refl (Hy ℝ) q20) q30
       let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       let q39 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q38
       have q40 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q39
       have q41 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q37 q40
       have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q7 q8) (Tropic.X.NF.atom q11 q7) (Tropic.X.NF.atom q11 q8) q41
       have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q29
       have q46 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q38) q29 q39 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q29 q44 q45
       have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q46 q43 q30
       have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q14 q13) (Tropic.X.NF.atom q11 q14) q42 q47
       have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
       have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q28
       have q56 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q38) q29 q39 q55 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
         (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q44 q54 q53
       have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q56 q43 q53
       let q59 := Scale.R.val (slack b q5)
       let q62 : (Tropic.Basis q11) := { base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q18) fun h => q23) (Tropic.fork q11 2 (fun h => q14) fun h => q59) }
       have q63 := @Iff.mp _ (¬Tropic.Cmp q11 q2 q23 q59) (@Iff.refl _) c
       have q66 := Tropic.checked q11 q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
       let q69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q69
       have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q69
       let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q36
       have q75 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q74 q73
       have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q39 q55) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q73 q74)
       have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q75 q76
       have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q36
       have q81 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q73 q74 q70 q80 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q79 q37 q53
       let q82 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q82
       have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q83
       have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q81 q84
       have q86 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q39 q83
       have q87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q86
       let q88 := q7 + q16
       let q89 := q8 + q59
       have q90 := Tropic.X.NF.add q11 q7 q16 q88 q39 q83 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q39 q83) rfl (Tropic.X.NF.atom q11 q7) (Tropic.X.NF.atom q11 q16) q86
       have q91 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q80 q70
       let q92 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q70 q80
       have q93 := Tropic.X.NF.add q11 q8 q59 q89 q80 q70 q92 (@Eq.refl (Hy ℝ) q89) (Tropic.X.NF.atom q11 q8) (Tropic.X.NF.atom q11 q59) q91
       have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q88 q89) q90 q93 q87
       have q95 := @Iff.mp (Scale.R.val (q6 + q15) ≤ Scale.R.val (slack b q4 + slack b q5)) (Tropic.Good q11 true true (Tropic.Op.sub q11 q88 q89)) (Tropic.Op.leSub q11 q88 q89) (@Iff.mp _ _ (@RTrop.le _ _ _)
         (@submod z qi1 m qi2 I qi3 d b q4 q5))
       have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q98 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q83 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q73 q74) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q82) q92 (@Cash.Proof.z (Hy ℝ)
         (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q97 q81 q53
       have q99 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q96 q98 q53
       have q100 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q94 q95) q99
       have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q102 := Tropic.X.NF.sub q11 q20 q16 q17 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q83 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q82) (Tropic.Op.subRow q11 q20 q16) (@Eq.refl (Hy ℝ) q20)
         (Tropic.X.NF.atom q11 q16) q101
       let q103 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
       have q104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q103)
       have q105 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q104
       have q106 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q18 q17) (Tropic.X.NF.atom q11 q18) q102 q105
       have q107 := Tropic.X.D.good _ true q14 false _ _ q106 (Tropic.Op.maxX q11 q17 q20)
       have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q83
       have q112 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q103) q83 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q103) (@Cash.Proof.z (Hy ℝ)
         (Tropic.X.NF.setup q11)) q83 q110 q111
       have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q92
       have q115 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q82) q92 q83 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q92 q101 q114
       have q116 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q38) q92
       have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q115 q116
       have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q55
       have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q55
       have q120 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) q39 q55 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q38) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q55 q96 q119
       have q121 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q120 q81 q118
       have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q131 := @Iff.mp _ (¬Tropic.Cmp q11 q2 q23 q18) (@Iff.refl _) (@nn _ qi1 m qi2 _ qi3 d b qi4 (q4 ⊔ q5))
       have q133 := Tropic.checked q11 q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
       have q135 := fun (q1 : ¬AlmostLE q2 q7 q8) => have q24 := (fun (q22 : ¬Tropic.Cmp q11 q2 q23 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q34 := (fun (q19 : ¬Tropic.Cmp q11 q12 q14 q21) =>
         have q32 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q31 q19) (Tropic.X.NF.atom q11 q14) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 q32 :) :);
         have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 :); have q51 := (fun (q49 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q14 q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q35
         (Tropic.Op.maxComp q11 q13 q20 q49) :); have q52 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q51) :); have q58 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q48 q52) q57 :);
         have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q62 1 q23 7 rfl rfl) _ _ (Tropic.spot_intro q11 q62 2 q14 7 rfl rfl) (Classical.byContradiction q24) q27 (Tropic.Mag.rootMark q11 q2) :); have q68 := (fun
         (q60 : Tropic.Promo q11 true q14 q59) => have q61 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) q35 :); have q65 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q62 2 q14 7 rfl rfl) _ _
         (Tropic.spot_intro q11 q62 3 q59 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q35 (Tropic.Mag.twoMark q11 q2) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q62 3 q59 7 rfl rfl) _ _
         (Tropic.spot_intro q11 q62 1 q23 7 rfl rfl) q63 q61 _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :) :); have q71 := (Tropic.X.D.lack q11 q14 true q59 q70 (Tropic.X.NF.atom q11 q59) q68 :);
         have q78 := (Tropic.X.D.plus _ _ _ _ _ _ q58 (Tropic.X.D.negate q11 true q14 q70 q73 q71 q72) q77 :); have q129 := (fun (q9 : ¬Tropic.Cmp q11 q12 q14 q18) => have q109 := (Tropic.X.D.small _ true _ true _ _
         (Tropic.X.NF.atom q11 q18) q9 :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q109 q108) q107 q112 :); have q122 := (Tropic.X.D.plus _ _ _ _ _ _ q78 (Tropic.X.D.plus _ _ _ _ _ _ q100 q113 q117) q121 :);
         have q124 := (Tropic.X.D.doneNeg q11 true q14 q55 q29 q122 (Tropic.X.NF.atom q11 q14) q123 :); have q125 := (Tropic.X.D.good _ _ q21 _ _ q29 (Tropic.X.NF.atom q11 q14) q124 :); have q126 := (Tropic.X.D.doneNeg _ _ _ _ _
         (Tropic.X.D.negate _ _ _ _ _ q125 q54) q31 q123 :); have q127 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxY q11 q13 q20) q126 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q35 q127 :) :);
         have q130 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q35 :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q62 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q11 q62 0 q18 7 rfl rfl)
         (Classical.byContradiction q129) q35 (Tropic.Mag.twoMark q11 q2) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q62 0 q18 7 rfl rfl) _ _ (Tropic.spot_intro q11 q62 1 q23 7 rfl rfl) q131 q130 _
         (Tropic.Mag.plus _ _ _ _ q64 _ q132) q133 :); (Tropic.Mag.finish _ _ q134 :)
       exact Classical.byContradiction q135))
  rw [show cut IPred.fullP = Sub.meet v by simp [cut],
    show cut IPred.emptyP = ⊤ by simp [cut], b.codes_top.release,slack_n] at t
  have c := b.codes_meet (l := by exact fun I => l I) (fun i => (h i).1)
  exact ⟨c,c.of_crisp (by unfold Crisp; (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2 qi3 qi4 _
                                         have q2 := Input.instLightGMarks z
                                         let q3 := Scale.R.val (slack b (release b (Sub.meet v)))
                                         have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.one q6
                                         have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q7) (@Iff.refl _) q4
                                         have q9 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                         let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q3 (@Scale.R.val z.G 0)
                                         let q11 := max q10 0
                                         let q12 := Tropic.Op.sub q6 q11 q10
                                         have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => max (0 - q3) 0)) (Tropic.fork q6 3 (fun h => q3)
                                           (Tropic.fork q6 4 (fun h => q12) fun h => q11)) }) 0 q7 9 rfl rfl
                                         have q14 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => max (0 - q3) 0)) (Tropic.fork q6 3 (fun h => q3)
                                           (Tropic.fork q6 4 (fun h => q12) fun h => q11)) }) 1 (Ej 5) 9 rfl rfl
                                         have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Ej 0) (Scale.v compileScale))
                                         have q16 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q15)
                                         have q17 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => max (0 - q3) 0)) (Tropic.fork q6 3 (fun h => q3)
                                           (Tropic.fork q6 4 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
                                         have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q14 q8 q9 _ q16 q17
                                         let q20 := Tropic.Step.two q6
                                         let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                         have q31 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps
                                           (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q32 := Tropic.X.NF.sub q6 q3 (Tropic.Step.zero q6) q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps
                                           (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3
                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.Op.subRow q6 q3 (Tropic.Step.zero q6)) (Tropic.X.NF.atom q6 q3) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6)) q31
                                         have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q29
                                         have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q34 q33
                                         have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q10) (Tropic.X.NF.atom q6 q11) q32 q35
                                         have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q39 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q34 q38 q37
                                         have q41 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q38 q31
                                         have q45 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q29
                                         have q46 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q11 (Tropic.Step.zero q6)) (Tropic.X.NF.atom q6 q11) rfl q45
                                         have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q54 := Tropic.X.NF.sub q6 (Tropic.Step.zero q6) q3 (0 - q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                           (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3
                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.Op.subRow q6 (Tropic.Step.zero q6) q3) rfl (Tropic.X.NF.atom q6 q3) q34
                                         have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (0 - q3) 0) (nat_lit 1)
                                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q55 q56
                                         have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (max (0 - q3) 0) (0 - q3)) (Tropic.X.NF.atom q6 (max (0 - q3) 0)) q54 q57
                                         have q59 := Tropic.X.D.good _ true q12 false _ _ q58 (Tropic.Op.maxX q6 (0 - q3) (Tropic.Step.zero q6))
                                         have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (0 - q3) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                           (⟨0, 1, 0⟩) rfl
                                         have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (max (0 - q3) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                           (⟨1, 0, 0⟩) rfl
                                         have q63 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q62 q31
                                         have q65 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps
                                           (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                           (Tropic.X.NF.setup q6))))
                                         have q67 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q55 q51 q37
                                         have q75 := fun (q1 : ¬Scale.Tiny compileScale q3) => have q23 := (fun (q22 : ¬Tropic.Cmp q6 (Scale.v compileScale) q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
                                           have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q9 :); have q28 := (fun (q24 : Tropic.Cmp q6 q20 q3 q11) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (@Tropic.spot_intro q6 _ 5 q11 9 rfl rfl) _ _ q13 (@Iff.mp _ _ (@Iff.refl _) t) (Tropic.Step.cmp_link _ _ _ _ q24 q25) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q13 q3 _
                                           (@Tropic.spot_intro q6 _ 3 q3 9 rfl rfl) (Classical.byContradiction q23) q9 (Tropic.Mag.rightMark _ _ _ _ q15)) _ (@Tropic.Mag.weak q6 _ _ q20 q3 _ (@Tropic.spot_intro q6 _ 3 q3 9 rfl rfl) q11 _
                                           (@Tropic.spot_intro q6 _ 5 q11 9 rfl rfl) q24 q25 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q26) :) :);
                                           have q30 := (Tropic.X.D.small q6 false q3 false q11 q29 (Tropic.X.NF.atom q6 q11) q28 :); have q44 := (fun (q21 : ¬Tropic.Cmp q6 q20 q3 q12) => have q40 := (Tropic.X.D.negate _ _ _ _ _
                                           (Tropic.X.D.small _ false _ true _ _ q36 q21) q39 :); have q42 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q30 q40 q41) (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q23) q9 q42 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q25 :); have q48 := (Tropic.Op.maxComp q6 q10 (Tropic.Step.zero q6) q47 :);
                                           have q49 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q11 (Tropic.Step.zero q6)) true q48 :); have q50 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q46 q49) q38 :);
                                           have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ q50 (Tropic.X.NF.atom q6 q11) q51 :); have q53 := (Tropic.X.D.good _ _ q12 _ _ q29 (Tropic.X.NF.atom q6 q11) q52 :); have q70 := (fun
                                           (q19 : ¬Tropic.Cmp q6 q20 q12 (max (0 - q3) 0)) => have q60 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 (max (0 - q3) 0)) q19 :); have q64 := (Tropic.X.D.plus _ _ _ _ _ _
                                           (Tropic.X.D.negate _ _ _ _ _ q60 q61) q59 q63 :); have q66 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q53 q38) q64 q65 :); have q68 := (Tropic.Step.sign_zero _ q12
                                           (Tropic.Op.maxX q6 q10 (Tropic.Step.zero q6)) (Tropic.X.D.doneNeg _ _ _ _ _ q66 q36 q67) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q25 q68 :) :);
                                           have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q47 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q13 q3 _
                                           (@Tropic.spot_intro q6 _ 3 q3 9 rfl rfl) (Classical.byContradiction q23) q9 (Tropic.Mag.rightMark _ _ _ _ q15)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q20 q3 _
                                           (@Tropic.spot_intro q6 _ 3 q3 9 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 4 q12 9 rfl rfl) (Classical.byContradiction q44) q25 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q20 q12 _
                                           (@Tropic.spot_intro q6 _ 4 q12 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 9 rfl rfl) (Classical.byContradiction q70) q47 (@Tropic.Mag.twoMark q6 _))) :);
                                           have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 9 rfl rfl) _ _ q13 (@Iff.mp _ _ (@Iff.refl _) (@nn z qi1 m p I qi2 d b qi4 _)) q71 _ q72
                                           (@Tropic.checked q6 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q73) :)
                                         exact Classical.byContradiction q75))⟩
