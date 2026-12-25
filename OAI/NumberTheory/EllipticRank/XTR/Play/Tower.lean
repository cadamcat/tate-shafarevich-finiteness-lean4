-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Lift
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
namespace Deck
variable {L : ℝˢ} {c : Cable E (peak G) D (peak H) L}
variable {d : Deck E} {e : Deck D}

private def ident (G : Scale) : Curve G := ⟨fun t => t,fun _ _ e => e,fun _ e => e,by exact fun I => plot_fun fun J r x a => ‹Plot x›⟩

omit [Deep G] in
private theorem bend_ident (X : E.Ray) : X.bend (ident G) = X := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (X.val w) (ident G).run (ident G).mono (ident G).mod (ident G).legal = X.val w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend X (ident G)).val w = X.val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (ident G).run x = x from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (ident G)) (@Curve.mod G (ident G)) (@Curve.legal G (ident G))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q1)) q0)); intros; rfl

set_option maxHeartbeats 4000000 in
/-- Recover squared distances from energies on wired sums. -/
theorem Wed.expense_sums (w : d.Wed c e)
    (h : ∀ t u, ∃ U, c.Wire (d.tok t + d.tok u) U) :
    d.Expense e L := by
  apply w.expense
  intro t u
  obtain ⟨U,x⟩ := h t (twin u)
  obtain ⟨U',x'⟩ := h (twin t) u
  have z : c.Twin d.bay _ _ U U' := ⟨(d.duo t).add (d.duo u).symm,x,x'⟩
  have cost := z.energy (f:=ident G) (g:=ident H) rfl (fun _ h => h)
  rw [bend_ident,bend_ident] at cost
  have val := ((w.duo t).add (w.duo u).symm z (.refl _)).symm.energy x.dst.mild
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (Ray.d2 (e.tok t) (e.tok u))
   let q3 := Scale.R.val (Ray.d2 (d.tok t) (d.tok u))
   let q4 := L * q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.v polish
   let q9 := Scale.R.val (Scale.res G q8)
   let q10 := Tropic.Step.one q7
   let q11 := Scale.R.val (Ray.energy (d.tok t + d.tok (twin u)))
   let q12 := q3 - q11
   have q13 := Bay.Beam.fst (Bay.Wave.beam (@Deck.duo _ qi1 κ C E d t))
   have q14 := Bay.Beam.d2 q13 (Bay.Wave.beam (@Deck.duo _ qi1 κ C E d u))
   have q16 := fun (q5 : Tropic.Cmp q7 q9 q10 q12) => Iff.mp (@Iff.refl _) q14 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q5)
   let q19 := q2 - q4
   let q20 := max q19 0
   let q21 := Tropic.Op.mul q7 L q12
   let q23 := Tropic.Step.two q7
   let q24 := Tropic.Step.zero q7
   let q25 := Tropic.Op.sub q7 q20 q24
   let q29 := Q 509000000
   have q31 := fun (q28 : Tropic.Good q7 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q7 true true q29) (Tropic.Op.ltNot q7 q24 q29) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q29 true q28)
   have q32 := Tropic.Step.cmp_link q7 q8 q29 q10 (@And.right _ _ (@QS_cmp _)) q31
   let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33
   have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q34
   have q36 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q20 q24) (Tropic.X.NF.atom q7 q20) (@Eq.refl (Hy ℝ) q24) q35
   let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q42 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q41
   have q43 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) L _ _ _ 1 q42
   have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q41
   let q47 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) L 1 q41
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q47
   have q49 := Tropic.X.NF.mul q7 L q3 q4 q45 q46 q48 (@Eq.refl (Hy ℝ) q4) (Tropic.X.NF.atom q7 L) (Tropic.X.NF.atom q7 q3) q44
   have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q51 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q51
   have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q52
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q50 q53
   have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) q49 q54
   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q34
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q47
   have q60 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q48 q34 q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q34 q57 q58
   have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q60 q56 q35
   have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q20 q19) (Tropic.X.NF.atom q7 q20) q55 q61
   have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33
   have q70 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q48 q34 q59 q69 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q57 q68 q67
   have q71 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q70 q56 q67
   let q74 := Scale.R.val (Ray.energy U)
   let q75 := L * q11
   let q76 := q74 - q75
   let q77 := max q76 0
   let q78 := Tropic.Step.cost q7 q9
   let q79 := Scale.R.val (Ray.energy (e.tok t + e.tok (twin u)))
   let q80 := q74 - q79
   let q81 := Scale.R.val (Scale.res H q8)
   let q82 := Tropic.Step.cost q7 q8
   let q83 := q8 - q81
   let q84 := q8 - q9
   let q85 := q2 - q79
   let q86 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => q10) (Tropic.fork q7 2 (fun h => q20) fun h => L)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                      (fun h => q21) fun h => q77) (Tropic.fork q7 6 (fun h => q78) (Tropic.fork q7 7 (fun h => q80) fun h => q9)))) (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Step.cost q7 q81)
     fun h => q81) (Tropic.fork q7 11 (fun h => q82) (Tropic.fork q7 12 (fun h => q29) fun h => Tropic.Step.cost q7 q29))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => Q 510000000) fun h => q83) (Tropic.fork q7 16 (fun h => q8)
     (Tropic.fork q7 17 (fun h => q84) fun h => q85)))) }
   have q87 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q10 q77) (@Iff.refl _) cost
   have q90 := Tropic.checked q7 q86 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   let q93 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q77 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q93
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q93
   let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q98
   have q100 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) L _ _ _ 1 q99
   have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
   let q102 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) L 1 q98
   let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q102
   have q104 := Tropic.X.NF.mul q7 L q11 q75 q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q98) q103 (@Eq.refl (Hy ℝ) q75) (Tropic.X.NF.atom q7 L) (Tropic.X.NF.atom q7 q11) q101
   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q74 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q106
   have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q107
   have q109 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q105 q108
   have q110 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q74 q75) (Tropic.X.NF.atom q7 q74) q104 q109
   have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q94
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q94
   let q115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q106
   have q116 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q94 q115 q107 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q94 q113 q114
   have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q111 q116 q112
   have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q77 q76) (Tropic.X.NF.atom q7 q77) q110 q117
   have q119 := Tropic.X.D.good _ true q20 false _ _ q118 (Tropic.Op.maxX q7 q76 q24)
   have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q115
   have q122 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q94 q115 q97 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q115 q120 q121
   have q123 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q103 q115
   have q124 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q103 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q94 q115) q97 q115 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q103 q115) q122 q123
   let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q59 q69
   have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q126 q115
   let q128 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q126 q115
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q128 q52
   have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q127 q129
   have q131 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q103 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q128 q52)
   have q132 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q130 q131
   have q134 := Tropic.spot_intro q7 q86 13 (Tropic.Step.cost q7 q29) 13 rfl rfl
   let q135 := Tropic.Mag.join q7 q23 q29
   let q136 := Tropic.Mag.join q7 q135 (Scale.v H)
   have q137 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q136)
   have q138 := Tropic.Mag.marked _ _ _ _ _ q134 (Tropic.Mag.rightMark _ _ _ _ q137)
   have q139 := Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.weak q7 q86 q136 q23 q29 _ (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) _ _ q134 (@Tropic.Step.cost_lb q7 q29) q31 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137))
   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q86 _ _ (@Tropic.Mag.ofOne q7 q86 _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl))) _ q139
   have q141 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q29 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q142 := Tropic.checked q7 q86 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))))))) 13 rfl rfl
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) q141 q32 _ q140 q142
   have q144 := Tropic.spot_intro q7 q86 14 (Q 510000000) 13 rfl rfl
   have q145 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q146 := @Iff.mp _ (¬Tropic.Cmp q7 q29 (Q 510000000) q10) (@Iff.refl _) (Q_gap q145)
   have q147 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q136)
   have q148 := Tropic.Mag.weak _ _ _ _ _ _ q144 _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@tall _ qi2) (Tropic.Step.cmp_z _ _ _ _ q146) q147
   have q149 := Tropic.checked q7 q86 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 14))))) 13 rfl rfl
   have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ q144 q146 q32 _ q148 q149
   have q153 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl)
   have q154 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q153)
   have q157 := fun (q155 : Tropic.Good q7 false false q82) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q155)
   have q162 := fun (q152 : Tropic.Cmp q7 q23 q82 q10) => have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q152 q157 (Tropic.Mag.rootMark q7 q23) :);
     have q159 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q154 _ q158) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q31 q159 :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) q141 q32 _ q160 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q161 :)
   have q163 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q162) q157
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q163 (Tropic.Mag.rightMark _ _ _ _ q137)
   have q167 := fun (q151 : ¬Tropic.Cmp q7 (Scale.v H) q8 q10) => have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) q151 q32 _ q164
     (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q166 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q150) q165 :); (Tropic.Mag.finish _ _ q166 :)
   have q168 := Tropic.Op.impApp _ _ (@Scale.res_approx H q8) (Classical.byContradiction q167)
   have q169 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v H) q10 q83) (@Iff.refl _) q168
   have q174 := fun (q172 : Tropic.Cmp q7 q81 q10 q80) => Iff.mp (@Iff.refl _) val (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q172)
   have q176 := Tropic.Mag.ofUnit _ _ q81 _ (Tropic.Mag.negUnit _ _ _ q153)
   have q179 := fun (q177 : Tropic.Good q7 false false q78) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q177)
   have q189 := Tropic.Mag.ofUnit _ _ q136 _ (Tropic.Mag.negUnit _ _ _ q153)
   have q190 := Tropic.Mag.scaleLB q7 q86 q136 q8 (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl)
   have q191 := Tropic.Mag.plus q7 q86 q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q189 (Tropic.Pack.spot (Nat.pow 13 11)) q190
   have q195 := fun (q188 : Tropic.Cmp q7 q23 q8 q83) => have q192 := (Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.plus q7 q86 q136 _ (@Tropic.Mag.weak q7 q86 q136 q23 q82 _ (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl) q8 _
     (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) (Tropic.Step.cost_ub _ _ q162) q157 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137)) _ (@Tropic.Mag.weak q7 q86 q136 q23 q8 _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) q83 _
     (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl) q188 q163 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137))) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q169 (Tropic.Step.cmp_link _ _ _ _ q188 q163) _ q192 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q194 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q143 q150) q193 :); (Tropic.Mag.finish _ _ q194 :)
   let q196 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q81 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q198 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   let q199 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q198
   have q200 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q199
   have q201 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q197 q200
   have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q81) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q81) q201
   let q203 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q196
   let q204 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q203 q199
   have q205 := Tropic.X.D.small q7 false q8 false q83 q204 q202 q195
   let q206 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q196
   have q208 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q203 q199 q206 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q199 q208 q200
   have q212 := fun (q187 : ¬Tropic.Cmp q7 q23 q8 q81) => have q207 := (Tropic.X.D.small q7 false q8 false q81 q206 (Tropic.X.NF.atom q7 q81) q187 :); have q210 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q207 q205 q209)
     (Tropic.X.NF.atom q7 q8) :); (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q162) q157 q210 :)
   have q213 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q212) q163
   have q214 := Tropic.spot_intro q7 q86 9 (Tropic.Step.cost q7 q81) 13 rfl rfl
   have q215 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) _ _ q214 (Tropic.Step.cost_lb q7 q81) q213 (Tropic.Mag.twoMark q7 q81)
   have q225 := @Iff.mp _ (¬Tropic.Cmp q7 q23 (Q 510000000) q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q226 := Tropic.Mag.weak _ _ _ _ _ _ q144 _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q146) (@Tropic.Mag.rightMark q7 _ q23 _ (@Tropic.Mag.rootMark q7 _))
   have q227 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ q144 q225 q32 _ q226 q149
   have q229 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q135 (Scale.v G))
   have q230 := Tropic.Mag.weak _ _ _ _ _ _ q144 _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q146) (Tropic.Mag.rightMark _ _ _ _ q229)
   have q231 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ q144 q225 q32 _ q230 q149
   have q232 := Tropic.Mag.joinOut _ _ _ _ q231 (@Tropic.Mag.forceOut q7 q86 _ q29 q10 _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ q144 q146 q32 _ q230 q149)
   have q235 := fun (q228 : ¬Tropic.Cmp q7 (Scale.v G) q8 q10) => have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) q228 q32 _
     (@Tropic.Mag.weak q7 q86 _ q29 q8 _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) q10 _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q163 (@Tropic.Mag.rightMark q7 _ q23 q29
     (@Tropic.Mag.leftMark q7 _ q135 _ q229))) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q232 q233) :)
   have q236 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q235)
   have q237 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q84) (@Iff.refl _) q236
   let q238 := Tropic.Mag.join q7 q23 (Scale.v G)
   have q239 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q238)
   have q246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q199
   let q247 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q249 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q248 q246
   have q250 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q9) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q9) q249
   let q251 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q199 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q247)
   have q253 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q253 q248 q67
   have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q256 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q247
   have q257 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q256
   have q258 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q255 q257
   have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q203 q256
   have q260 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q258 q259
   have q262 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q208 q257
   have q268 := Tropic.Mag.scaleLB _ _ q136 _ _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl)
   let q273 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q79 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
   have q274 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q274 q108
   have q276 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q74 q79) (Tropic.X.NF.atom q7 q74) (Tropic.X.NF.atom q7 q79) q275
   let q277 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q273
   have q282 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q86 _ q81 _ q214 (@Tropic.Mag.rightMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q86 _ q23 q81 _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) _ _ q214
     (Tropic.Step.cost_lb q7 q81) q213 (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _)))
   have q283 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q86 _ q23 q82 _ (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) (Tropic.Step.cost_ub _ _ q162) q157
     (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q86 _ q23 q8 _ (Tropic.spot_intro q7 q86 16 q8 13 rfl rfl) q81 _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) (Classical.byContradiction q212) q163
     (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _)))
   have q284 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q86 11 q82 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q282 _ q283) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true))
   have q285 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q31 q284
   have q286 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 12 q29 13 rfl rfl) q141 q32 _ q285 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true))
   have q288 := Bay.Beam.fst (Bay.Wave.beam (@Deck.duo _ qi2 μ B D e t))
   have q289 := Bay.Beam.d2 q288 (Bay.Wave.beam (@Deck.duo _ qi2 μ B D e u))
   have q291 := fun (q287 : Tropic.Cmp q7 q81 q10 q85) => Iff.mp (@Iff.refl _) q289 (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q287)
   have q325 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q274 q53
   have q326 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q79) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q79) q325
   have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q329 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q273
   let q330 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q51
   have q331 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q277 q52 q329 q330 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q274 q328 q67
   have q332 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q333 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q46
   have q334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q332 q333
   have q335 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q11) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q11) q334
   have q336 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q100 rfl
   let q337 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q102
   have q338 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q337 q48
   have q339 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q336 q44 q338
   have q340 := Tropic.X.NF.mul q7 L q12 q21 q45 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q98) q46) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q337 q48) (@Eq.refl
     (Hy ℝ) q21) (Tropic.X.NF.atom q7 L) q335 q339
   have q341 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q329 q337
   have q342 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q330 q48
   have q343 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q337 q329) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q48 q330)
   have q344 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q341 q342 q343
   have q346 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q337
   have q347 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q337 q329 q277 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q337 q274 q346
   have q348 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q107 q48
   let q349 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q48 q107
   have q350 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q349 q330
   have q351 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q348 q350
   have q352 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q337 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q349 q330)
   have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q347 q351 q352
   have q354 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q69
   have q355 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q59 q69 q48 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q69 q50 q354
   have q356 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q69
   have q357 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q126 q115 q48 q107 q69 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q69 q355 q113 q356
   have q358 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q128 q52 q349 q330 q69 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q69 q357 q328 q356
   have q359 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q111 q358 q354
   have q361 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q371 := @Cable.budget G κ C H μ B E (peak G) D (peak H) L c
   have q379 := Tropic.checked q7 q86 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
   have q381 := fun (q1 : ¬AlmostLE (Scale.R.val (peak G)) q2 q4) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 q9 q10 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q39 := (fun (q22 : ¬Tropic.Cmp q7 q23 q20 q25) =>
     have q37 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q36 q22) (Tropic.X.NF.atom q7 q20) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q32 q37 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) q32 :); have q65 := (fun (q63 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q20 q19)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q40 (Tropic.Op.maxComp q7 q19 q24 q63) :);
     have q66 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q65) :); have q72 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q62 q66) q71 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) (Classical.byContradiction q27) q32 (Tropic.Mag.rootMark q7 q9) :); have q92 := (fun (q73 : Tropic.Cmp q7 q23 q20 q77) =>
     have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 5 q77 13 rfl rfl) q73 q40 (Tropic.Mag.twoMark q7 q9) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q86 5 q77 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q87 (Tropic.Step.cmp_link _ _ _ _ q73 q40) _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) q90 :); (Tropic.Mag.finish _ _ q91 :) :);
     have q95 := (Tropic.X.D.small q7 true q20 true q77 q94 (@Tropic.X.NF.atom q7 _) q92 :); have q125 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q7 true q20 q94 q97 q95 q96) q119 q124 :); have q272 := (fun
     (q133 : Tropic.Promo q7 false q20 q80) => have q175 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q133) q40 :); have q183 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 7 q80 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q133) q40 (Tropic.Mag.twoMark q7 q81) :); have q185 := (fun (q171 : Tropic.Cmp q7 q23 q78 q10) => have q180 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q171 q179 (Tropic.Mag.twoMark q7 q81) :); have q181 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q176 _ q180) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl)
     (Classical.byContradiction q27) q32 q181 :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 7 q80 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q174 q175 _ (Tropic.Mag.plus _ _ _ _ q182 _ q183)
     (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q184 :) :); have q216 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q185) q179 :); have q222 := (fun (q186 : Tropic.Cmp q7 q23 q9 q81) =>
     have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) q186 q216 (Tropic.Mag.twoMark q7 q81) :); have q218 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q86 q81 _ (@Tropic.Mag.weak q7 q86 q81 q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q9 _ (@Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) (Tropic.Step.cost_ub _ _ q185) q179 (Tropic.Mag.twoMark q7 q81)) _
     (@Tropic.Mag.marked q7 q86 q81 q81 _ (@Tropic.spot_intro q7 q86 9 _ 13 rfl rfl) (@Tropic.Mag.rootMark q7 q81))) _ (Tropic.Mag.plus _ _ _ _ q215 _ q217) :); have q219 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _ q218 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) (Classical.byContradiction q27) q32 q219 :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 7 q80 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q174 q175 _ (Tropic.Mag.plus _ _ _ _ q220 _ q183) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q221 :) :);
     have q223 := (Tropic.X.D.small q7 false q9 false q81 q206 (Tropic.X.NF.atom q7 q81) q222 :); have q240 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q185) q179 q239 :); have q245 := (fun (q224 : Tropic.Cmp q7 q23 q9 q84) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 17 q84 13 rfl rfl) q224 q216 q239 :); have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q86 _ _ (@Tropic.Mag.ofUnit q7 q86 _ _ (Tropic.Mag.negUnit _ _ _ q153)) _ (@Tropic.Mag.scaleLB q7 q86 _ q9 _
     (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 17 q84 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q237
     (Tropic.Step.cmp_link _ _ _ _ q224 q216) _ q242 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q243) :) :);
     have q252 := (Tropic.X.D.small q7 false q9 true q84 q251 q250 q245 :); have q266 := (fun (q170 : ¬Tropic.Cmp q7 q23 q9 q83) => have q261 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q252 q254)
     (Tropic.X.D.small _ false _ false _ _ q202 q170) q260 :); have q263 := (Tropic.X.D.plus q7 false q9 q206 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q203 q256) q256 q223 q261 q262 :); have q264 := (Tropic.X.D.donePos _ _ _ _ q263
     (Tropic.X.NF.atom q7 q9) :); (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q185) q179 q264 :) :); have q267 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q266) q216 :); have q269 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q189 _ q268) _ (@Tropic.Mag.plus q7 q86 q136 _ (@Tropic.Mag.weak q7 q86 q136 q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q185) q179 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137)) _ (@Tropic.Mag.weak q7 q86 q136 q23 q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) q83 _ (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl)
     (Classical.byContradiction q266) q216 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137))) :); have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q169 q267 _ q269 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q271 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q150) q270 :);
     (Tropic.Mag.finish _ _ q271 :) :); have q278 := (Tropic.X.D.lack q7 q20 false q80 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q277 q107) q276 q272 :); have q324 := (fun (q279 : Tropic.Promo q7 true q20 q85) =>
     have q292 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q279) q40 :); have q299 := (fun (q281 : Tropic.Cmp q7 q23 q78 q10) => have q293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q86 _ _
     (Tropic.Mag.negUnit _ _ _ q153)) _ (@Tropic.Mag.weak q7 q86 _ q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q10 _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q281 q179 (@Tropic.Mag.leftMark q7 _ q23 q81
     (@Tropic.Mag.rootMark q7 _))) :); have q294 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _ q293 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q295 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) (Classical.byContradiction q27) q32 q294 :); have q296 := (Tropic.Mag.plus _ _ _ _ q295 _ (@Tropic.Mag.weak q7 q86 _ q23 q20 _
     (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) q85 _ (Tropic.spot_intro q7 q86 18 q85 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q279) q40 (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) :);
     have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 18 q85 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q291 q292 _ q296 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q286 q297) :) :); have q301 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q86 _ q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q299) q179 (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.marked q7 q86 _ q81 _ q214 (@Tropic.Mag.rightMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) :); have q308 := (fun
     (q300 : Tropic.Cmp q7 q23 q9 q81) => have q302 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q86 _ q23 q81 _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) _ _ q214 (Tropic.Step.cost_lb q7 q81) q213 (@Tropic.Mag.leftMark q7 _ q23 q81
     (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q86 _ q23 q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) q81 _ (Tropic.spot_intro q7 q86 10 q81 13 rfl rfl) q300 (@Tropic.Step.cmp_link q7 q23 q78 q9
     (Tropic.Step.cost_ub _ _ q299) q179) (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) :); have q303 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q301 _ q302)
     (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl)
     (Classical.byContradiction q27) q32 q303 :); have q305 := (Tropic.Mag.plus _ _ _ _ q304 _ (@Tropic.Mag.weak q7 q86 _ q23 q20 _ (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) q85 _ (Tropic.spot_intro q7 q86 18 q85 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q279) q40 (@Tropic.Mag.leftMark q7 _ q23 q81 (@Tropic.Mag.rootMark q7 _))) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 18 q85 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q291 q292 _ q305 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q286 q306) :) :);
     have q309 := (Tropic.X.D.small q7 false q9 false q81 q206 (Tropic.X.NF.atom q7 q81) q308 :); have q311 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q299) q179 :); have q314 := (fun (q310 : Tropic.Cmp q7 q23 q9 q84) =>
     have q312 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 17 q84 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q237 (Tropic.Step.cmp_link _ _ _ _ q310 q311) _ (@Tropic.Mag.plus q7 q86 q238 _
     (@Tropic.Mag.plus q7 q86 q238 _ (@Tropic.Mag.ofUnit q7 q86 q238 _ (Tropic.Mag.negUnit _ _ _ q153)) _ (@Tropic.Mag.scaleLB q7 q86 q238 q9 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl))) _ (@Tropic.Mag.plus q7 q86 q238 _
     (@Tropic.Mag.weak q7 q86 q238 q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) (Tropic.Step.cost_ub _ _ q299) q179 q239) _ (@Tropic.Mag.weak q7 q86 q238 q23 q9 _
     (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) q84 _ (Tropic.spot_intro q7 q86 17 q84 13 rfl rfl) q310 q311 q239))) (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q227 q312) :) :); have q315 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q250 q314) q254 :); have q319 := (fun (q280 : ¬Tropic.Cmp q7 q23 q9 q83) =>
     have q316 := (Tropic.X.D.plus _ _ _ _ _ _ q315 (Tropic.X.D.small _ false _ false _ _ q202 q280) q260 :); have q317 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q309 q316 q262) (Tropic.X.NF.atom q7 q9) :);
     (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q299) q179 q317 :) :); have q320 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q319) q311 :); have q321 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q189 _ q268) _ (@Tropic.Mag.plus q7 q86 q136 _ (@Tropic.Mag.weak q7 q86 q136 q23 q78 _ (Tropic.spot_intro q7 q86 6 q78 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q299) q179 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137)) _ (@Tropic.Mag.weak q7 q86 q136 q23 q9 _ (Tropic.spot_intro q7 q86 8 q9 13 rfl rfl) q83 _ (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl)
     (Classical.byContradiction q319) q311 (@Tropic.Mag.leftMark q7 q136 q23 q29 q137))) :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 15 q83 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q169 q320 _ q321 (@Tropic.checked q7 q86 _ 13 rfl (@Eq.refl Bool true)) :); have q323 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q150) q322 :);
     (Tropic.Mag.finish _ _ q323 :) :); have q327 := (Tropic.X.D.lack q7 q20 true q85 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q277 q52) q326 q324 :); have q367 := (fun (q18 : ¬Tropic.Promo q7 false q20 q21) =>
     have q345 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q327 q331) (Tropic.X.D.lack _ _ _ _ _ q340 q18) q344 :); have q360 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q72 q125 q132)
     (Tropic.X.D.plus _ _ _ _ _ _ q278 q345 q353) q359 :); have q362 := (Tropic.X.D.doneNeg q7 true q20 q69 q34 q360 (Tropic.X.NF.atom q7 q20) q361 :); have q363 := (Tropic.X.D.good _ _ q25 _ _ q34 (Tropic.X.NF.atom q7 q20) q362 :);
     have q364 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q363 q68) q36 q361 :); have q365 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q7 q19 q24) q364 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q39) q40 q365 :) :); have q368 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q367) :); have q370 := (fun (q17 : Tropic.Good q7 false false q12) => Tropic.Step.cmp_link _ q23 _ _ q368 q40
     (Tropic.Step.prod_right q7 L q12 q21 rfl q17) :); have q374 := (fun (q372 : Tropic.Good q7 false false L) => Tropic.Step.cmp_link _ q23 _ _ q368 q40 (Tropic.Step.prod_left q7 L q12 q21 rfl q372) :);
     have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q86 3 L 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) (And.right q371) q374 (Tropic.Mag.rootMark q7 q9) :); have q376 := (Tropic.Mag.weak _ _ _ q23 _ _
     (Tropic.spot_intro q7 q86 2 q20 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 4 q21 13 rfl rfl) q368 q40 (Tropic.Mag.twoMark q7 q9) :); have q377 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q86 q9 _ (@Tropic.Mag.ofMul q7 q86 L _
     (Tropic.spot_intro q7 q86 3 L 13 rfl rfl) q12 _ (@Tropic.spot_intro q7 q86 0 q12 13 rfl rfl) q21 _ (@Tropic.spot_intro q7 q86 4 q21 13 (@Eq.refl (Hy ℝ) q21) rfl) (@Eq.refl (Hy ℝ) q21)
     (@Tropic.Step.cmp_link q7 q23 q20 q21 q368 q40))) _ q376 :); have q378 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q86 q9 _ (@Tropic.Mag.ofUnit q7 q86 q9 _ (Tropic.Mag.negUnit _ _ _ q153)) _ q88) _
     (Tropic.Mag.plus _ _ _ _ q375 _ q377) :); have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q86 0 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q86 1 q10 13 rfl rfl) q16 q370 _ q378 q379 :); (Tropic.Mag.finish _ _ q380 :)
   exact Classical.byContradiction q381)

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {O : C.Obj} {P : Recipient B} {I : NSA.Obj.{0}}

set_option maxHeartbeats 4000000 in
/-- Cable into actual via `Carries`. -/
private theorem vertical [Testable I] [Nonempty I]
    (v : Carries O P) (st : Stack O V) (big : ¬ledgerD.Tiny V.dim.val)
    (fi : Fits I) (f : Fits Ω)
    (X : I → (room Ω pos).Ray) (l : Legal X) (box : ∀ i, (X i).ZBox maxRad) :
    ∃ (W : B.Obj) (ok : W.Sub → Prop) (wt : 0 < W.dim)
      (m : Ladder V (peak G) W (peak H) (Q 0)) (Y : I → (room Ω wt).Ray),
      P W ok ∧ Legal Y ∧ (∀ i, (Y i).ZBox maxRad) ∧
      (∀ i w t, ok ((Y i w).cut t)) ∧
      ∀ i, (m.cable Ω pos wt).Wire (X i) (Y i) := by
  obtain ⟨W,ok,Z,p,wt,lz,b,safe,trans⟩ := v _ st big _ (fi.prod f).cloud
    maxRad (by (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 maxRad
                have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))
                let q6 := Tropic.Step.zero q3
                have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507400000))) (hnatCast (QN 507400000)) (Cash.NSARules.int_nat (QN 507400000))
                have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                  (Tropic.X.NF.setup q3)))
                have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507400000)) (hintCast (hnatCast (QN 507400000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                  (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                  (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast (QN 507400000))) q12
                have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                  (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))) false (hnatCast (QN 507400000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                  (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (hnatCast (QN 507400000)))
                  (Cash.NSARules.nat_nonneg (QN 507400000))
                have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                  (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000))))) q4 q17
                exact Classical.byContradiction (fun (q1 : ¬0 ≤ maxRad) => q1 q18))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          rename_i qi1 _ _ _ _ _ _
                                                                                          have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 510000000 rfl
                                                                                          let q3 := fixed ℝ
                                                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                          let q6 := Q 507400000
                                                                                          let q7 := Tropic.Step.one q5
                                                                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q2)
                                                                                          have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                          let q10 := QN 507400000
                                                                                          let q11 : (Hy ℝ) := hintCast (hnatCast q10)
                                                                                          let q12 : (Hy ℝ) := hnatCast q10
                                                                                          let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h =>
                                                                                                                             Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => Q 510000000) (Tropic.fork q5 4 (fun h => q11) fun h => q12)) }
                                                                                          have q14 := Tropic.spot_intro q5 q13 2 (Tropic.Step.cost q5 q6) 11 rfl rfl
                                                                                          let q15 := Tropic.Step.two q5
                                                                                          let q16 := Scale.v (QS 510000000)
                                                                                          have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q15 q6) q16)
                                                                                          have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                                                          have q21 := fun (q19 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6)
                                                                                            (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q19)
                                                                                          have q22 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ q14 (Tropic.Step.cost_lb q5 q6) q21
                                                                                            (@Tropic.Mag.leftMark q5 _ q15 q6 (Tropic.Mag.leftMark _ _ _ _ q17))
                                                                                          have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q14 q18) _ q22
                                                                                          have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl))) _ q23
                                                                                          have q25 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                          have q26 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                                          have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) q25 q9 _ q24 q26
                                                                                          have q28 := Tropic.spot_intro q5 q13 3 (Q 510000000) 11 rfl rfl
                                                                                          have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 11 rfl rfl) _ _ q28 q8 q9 _ (@Tropic.Mag.weak q5 q13 _ q16 _ _ q28 q7 _
                                                                                            (Tropic.spot_intro q5 q13 0 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 _ _ q16 q17))
                                                                                            (@Tropic.checked q5 q13 _ 11 rfl rfl)
                                                                                          let q31 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q12 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                                                          let q32 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31
                                                                                          have q34 := Tropic.Op.aliasEq q5 q11 q12 (Cash.NSARules.int_nat q10)
                                                                                          have q35 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                                                                                          have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                                                                                          have q37 := Tropic.X.NF.scale q5 q12 q11 q32 q32 0 1 0 0 (@Eq.refl Bool true) q34 (Tropic.X.NF.atom q5 q12) q36
                                                                                          have q40 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                                                          have q43 := Tropic.X.D.good q5 true q11 false q12 q32 (Tropic.X.NF.atom q5 q12) (Cash.NSARules.nat_nonneg q10)
                                                                                          let q44 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                                                          have q45 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q46 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q32
                                                                                          let q47 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q44
                                                                                          let q48 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q44
                                                                                          have q49 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q32 q47 q48 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q32 q45 q46
                                                                                          have q50 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q12 q6) (Tropic.X.NF.atom q5 q12) (Tropic.X.NF.atom q5 q6) q49
                                                                                          have q51 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 q6) (@QN_cast _))
                                                                                          have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q53 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                                                          let q54 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q31
                                                                                          have q55 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q32 q47 q54 q48 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                                                            (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q52 q45 q53
                                                                                          have q56 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q50 q51) q55
                                                                                          have q57 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q54
                                                                                          have q58 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q54 q48 q47 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q54 q45 q57
                                                                                          have q60 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q62 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q78 := fun (q1 : ¬Scale.Mod ledgerD (hintCast maxRad)) => have q39 := (fun (q30 : ¬Tropic.Cmp q5 q15 q11 q12) =>
                                                                                            have q33 := (Tropic.X.D.small q5 false q11 false q12 q32 (Tropic.X.NF.atom q5 q12) q30 :); (Tropic.Step.cmp_z q5 q16 q11 q7 q1
                                                                                            (Tropic.X.D.donePos _ _ _ _ q33 q37) :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q11 11 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 q16 q11 q7 q1) q40 :); have q67 := (fun
                                                                                            (q42 : ¬Tropic.Cmp q5 q15 q12 q6) => have q59 := (Tropic.X.D.small q5 true q12 true q6 q48 (Tropic.X.NF.atom q5 q6) q42 :);
                                                                                            have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q5 true q12 q48 q47 q59 q60) q56 q58 :);
                                                                                            have q63 := (Tropic.X.D.doneNeg q5 true q12 q54 q32 q61 (Tropic.X.NF.atom q5 q12) q62 :); have q64 := (Tropic.X.D.good q5 true q11 true q12 q32
                                                                                            (Tropic.X.NF.atom q5 q12) q63 :); have q65 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q64 q52) q37 q62 :);
                                                                                            have q66 := (Tropic.Step.sign_zero q5 q11 (Tropic.X.D.donePos q5 true q11 q32 q43 q37) q65 :); (Tropic.Step.cmp_z q5 q16 q11 q7 q1 q66 :) :);
                                                                                            have q72 := (fun (q68 : Tropic.Good q5 false false q12) => have q69 := (Tropic.X.D.good q5 true q11 true q12 q32 (Tropic.X.NF.atom q5 q12)
                                                                                            (Tropic.Step.of_zero q5 q12 true q68) :); have q70 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q69 q52) q37 q62 :);
                                                                                            have q71 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos q5 true q11 q32 q43 q37) q70 :); (Tropic.Step.cmp_z q5 q16 q11 q7 q1 q71 :) :);
                                                                                            have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl)
                                                                                            (Classical.byContradiction q67) q72 q40 :); have q74 := (Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q41 _ q73) :);
                                                                                            have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.ofUnit q5 q13 _ _ (@Tropic.Mag.ofOne q5 q13 _
                                                                                            (Tropic.spot_intro q5 q13 0 q7 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q14 q18)) _ q74 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                            (Tropic.spot_intro q5 q13 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q11 11 rfl rfl) q1 q9 _ q75 (@Tropic.checked q5 q13 _ 11 rfl
                                                                                            (@Eq.refl Bool true)) :); have q77 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q29) q76 :); (Tropic.Mag.finish _ _ q77 :)
                                                                                          exact Classical.byContradiction q78))
    (fun t => X (ifst t) (isnd t)) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_val J) (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                         (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                         (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω) J) ‹Plot x›)))) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (room Ω pos).Ω) J) ‹Plot x›))) (fun t => box ..)
  have : Nonempty (I ×ᵢ Ω) := ⟨ipair (Classical.ofNonempty) (Classical.ofNonempty)⟩
  obtain ⟨m,step⟩ := Ladder.of_transfer (p:=peak G) (q:=peak H)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _ _ _ _ _ _
         let q2 := Scale.v polish
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.one q5
         have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
         let q8 := Q 509000000
         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
         have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
         let q11 := Scale.R.val (Scale.res G q2)
         let q12 := q2 - q11
         let q13 := Tropic.Step.cost q5 q2
         have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q15 := Tropic.Op.sub q5 2 q2
         let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3 (fun h => q2) fun h => q15))) (Tropic.fork q5 6
           (Tropic.fork q5 5 (fun h => Q 510000000) fun h => q8) (Tropic.fork q5 7 (fun h => 2) (Tropic.fork q5 8 (fun h => q11) fun h => Tropic.Step.cost q5 q11))) }
         have q17 := Tropic.spot_intro q5 q16 5 (Q 510000000) 15 rfl rfl
         have q18 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))
         have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
         have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ q17 q9 q10 _ q18 q19
         let q22 := Tropic.Step.two q5
         have q25 := fun (q23 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q23)
         have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl)
         have q27 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q26)
         have q30 := fun (q28 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
         have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
         have q35 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
         have q37 := fun (q21 : Tropic.Cmp q5 q22 q13 q6) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q21 q30 (Tropic.Mag.rootMark q5 q22) :);
           have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q31) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 6 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) q25 q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 6 q8 15 rfl rfl) q34 q10 _ q33 q35 :); (Tropic.Mag.finish _ _ q36 :)
         have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
         have q39 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 q38
         have q41 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
           (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
         have q43 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
         have q44 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q43
         have q47 := fun (q40 : ¬Tropic.Promo q5 true q6 q2) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q40 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q44 :); (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 1 (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
         have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
         have q49 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
         have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (And.left (QS_cmp 509000000)) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
           (Tropic.Mag.leftMark _ _ _ _ q49)
         have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.negUnit q5 q16 _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q39 _ q50)
         have q52 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ q51 (@Tropic.checked q5 q16 _ 15 rfl rfl)
         have q53 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q52
         have q54 := Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q5 q16 _ q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (@Tropic.Step.cost_lb q5 q2)
           (Tropic.Step.cmp_link _ q22 _ _ q48 q10) q38)
         have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl))) _ q54
         have q58 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q3 q10 _ q55
           (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q56) :)
         have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q58)
         have q60 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q59
         have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
         have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q16 q12 _ (@Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _
           (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
         have q66 := fun (q64 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q64)
         have q67 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (Classical.byContradiction q66)
         have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q67 2
         have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q63) _ q68
         have q72 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q2)
         have q73 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q72)
         have q74 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q2)
         have q75 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q22 _ _ q48 q10) q74
         have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q26) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
         have q80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 9 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q11)
         have q81 := Tropic.Mag.ofUnit _ _ q11 _ q26
         have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ q62) _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
         have q89 := fun (q84 : Tropic.Cmp q5 q22 q2 q6) => have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ (@Tropic.Mag.plus q5 q16 q22 _ q27 _ (@Tropic.Mag.plus q5 q16 q22 _
           (@Tropic.Mag.weak q5 q16 q22 q22 q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 (Tropic.Mag.rootMark q5 q22)) _
           (@Tropic.Mag.weak q5 q16 q22 q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q84 (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.rootMark q5 q22))))
           (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q86 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q26) _ q86 :);
           have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q37 q10 _ q87 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
         have q90 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q89
         have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q90 2
         have q95 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q47)
         have q97 := fun (q82 : ¬Tropic.Cmp q5 q22 q2 q15) => have q92 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q82 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.spot
           (Nat.pow 15 4)) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q83) _ q93 :);
           (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
              (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 4)))) q94 0
              (@Tropic.checked q5 q16 _ 15 rfl rfl) q95 :)
         have q98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
         have q113 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _
           (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
         have q115 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Mag.rootMark q5 q2)
         have q116 := Tropic.Mag.ofUnit _ _ q2 _ q26
         have q128 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) 15 rfl rfl
         have q136 := fun (q134 : Tropic.Good q5 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Step.sign_zero _ _ q134 q43)
         have q140 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q26)
         have q141 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl)
         have q143 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
         have q145 := fun (q1 : ¬(Grow q2 (Scale.R.val (peak G)) 1 ∧ Grow (Scale.R.val (peak G)) q2 1)) => have q130 := (fun (q70 : Tropic.Promo q5 true q15 q11) => have q99 := (Tropic.Step.cmp_link _ q22 _ _
           (Tropic.Step.promo_cmp _ _ _ _ q70) q98 :); have q100 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q11) q99
           (Tropic.Mag.twoMark q5 q11) :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q5 q16 q11 _ (@Tropic.Mag.weak q5 q16 q11 q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q15 _
           (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.weak q5 q16 q11 q22 q15 _
           (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) q98 (Tropic.Mag.twoMark q5 q11))) :); have q102 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q81 _ q80) _ q101 :); have q104 := (fun (q79 : ¬Tropic.Cmp q5 q11 q2 q6) => have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q79 q10 _ q102 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :); have q106 := (fun (q78 : Tropic.Cmp q5 q2 q11 q6) => have q105 := (@And.intro (Grow q2
           (Scale.R.val (peak G)) 1) (Grow (Scale.R.val (peak G)) q2 1) q78 (Classical.byContradiction q104) :); (q1 q105 :) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 _ (@Tropic.Mag.weak q5 q16 _ _ q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (@Scale.R.mod G _) q99
           (@Tropic.Mag.leftMark q5 _ _ q2 q72)) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q109 := (fun (q71 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q71 q10 _ q76 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q107) :) :);
           have q110 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q109) :); have q111 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q110 :); have q119 := (fun
           (q114 : Tropic.Cmp q5 q22 q11 q2) => have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q115) _ (@Tropic.Mag.plus q5 q16 q2 _ (@Tropic.Mag.weak q5 q16 q2 q22 q2 _
           (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (@Tropic.Mag.twoMark q5 q2)) _
           (@Tropic.Mag.weak q5 q16 q2 q22 q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q114 q99 (@Tropic.Mag.twoMark q5 q2))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 _ q117 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
           have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q119 :); have q124 := (fun (q112 : ¬Tropic.Promo q5 false q11 q12) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q112 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q120 (Tropic.Pack.spot (Nat.pow 15 0)) q121 :);
           (Tropic.Lin.finish q5 q16 true q11 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
           (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 0))))
           (Tropic.Lin.plus _ _ _ _ _ q113 _ q122) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q70) :) :); have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :);
           have q126 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 :); have q127 := (Tropic.Mag.weak _ _ _ q22 _ _
           (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q125 q99 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q111 (Tropic.Step.cmp_link _ q22 _ _ q125 q99) _ (Tropic.Mag.plus _ _ _ _ q126 _ q127) q128 :); (Tropic.Mag.finish _ _ q129 :) :);
           have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q130 :); have q138 := (fun (q61 : ¬Tropic.Promo q5 true q15 q12) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q61 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q132 :);
           (Tropic.Lin.finish q5 q16 true q15 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q133) 0
           (@Tropic.checked q5 q16 _ 15 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) _
           (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q22 q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 (Tropic.Mag.twoMark q5
           (Scale.v G))) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Classical.byContradiction q97)
           (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q16 _ q22 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q139 q98
           (Tropic.Mag.twoMark q5 (Scale.v G))))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q60
           (Tropic.Step.cmp_link _ q22 _ _ q139 q98) _ q142 q143 :); (Tropic.Mag.finish _ _ q144 :)
         exact Classical.byContradiction q145)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _ _ _ _ _
                                                     let q2 := Scale.v polish
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                     let q8 := Q 509000000
                                                     have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                                                     have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                     let q11 := Scale.R.val (Scale.res H q2)
                                                     let q12 := q2 - q11
                                                     let q13 := Tropic.Step.cost q5 q2
                                                     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q15 := Tropic.Op.sub q5 2 q2
                                                     let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3
                                                                                        (fun h => q2) fun h => q15))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Q 510000000) fun h => q8) (Tropic.fork q5 7 (fun h => 2) (Tropic.fork q5 8
                                                       (fun h => q11) fun h => Tropic.Step.cost q5 q11))) }
                                                     have q17 := Tropic.spot_intro q5 q16 5 (Q 510000000) 15 rfl rfl
                                                     have q18 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _
                                                       (@Tropic.Mag.rootMark q5 _))
                                                     have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                                                     have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ q17 q9 q10 _ q18 q19
                                                     let q22 := Tropic.Step.two q5
                                                     have q25 := fun (q23 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q5 q8 true q23)
                                                     have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl)
                                                     have q27 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                     have q30 := fun (q28 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                     have q35 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                                                     have q37 := fun (q21 : Tropic.Cmp q5 q22 q13 q6) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q21 q30 (Tropic.Mag.rootMark q5 q22) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _
                                                       (Tropic.Mag.plus _ _ _ _ q27 _ q31) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 6 q8 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) q25 q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 6 q8 15 rfl rfl) q34 q10 _ q33 q35 :); (Tropic.Mag.finish _ _ q36 :)
                                                     have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v H))
                                                     have q39 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 q38
                                                     have q41 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                     have q43 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
                                                     have q44 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q43
                                                     have q47 := fun (q40 : ¬Tropic.Promo q5 true q6 q2) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q40 :);
                                                       have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q44 :);
                                                       (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 1 (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                     have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                                                     have q49 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v H))
                                                     have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (And.left (QS_cmp 509000000))
                                                       (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.leftMark _ _ _ _ q49)
                                                     have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.negUnit q5 q16 _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl)))) _
                                                       (Tropic.Mag.plus _ _ _ _ q39 _ q50)
                                                     have q52 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ q51 (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                     have q53 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q52
                                                     have q54 := Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q5 q16 _ q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl)
                                                       (@Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q22 _ _ q48 q10) q38)
                                                     have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl))) _ q54
                                                     have q58 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v H) q2 q6) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q3 q10 _ q55 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q56) :)
                                                     have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx H q2) (Classical.byContradiction q58)
                                                     have q60 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v H) q6 q12) (@Iff.refl _) q59
                                                     have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                                                     have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q16 q12 _
                                                       (@Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
                                                     have q66 := fun (q64 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q64)
                                                     have q67 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) (Classical.byContradiction q66)
                                                     have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q67 2
                                                     have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q63) _ q68
                                                     have q72 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v H) q2)
                                                     have q73 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q72)
                                                     have q74 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v H) q2)
                                                     have q75 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Step.cost_lb q5 q2)
                                                       (Tropic.Step.cmp_link _ q22 _ _ q48 q10) q74
                                                     have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q26) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                     have q80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 9 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q11)
                                                     have q81 := Tropic.Mag.ofUnit _ _ q11 _ q26
                                                     have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ q62) _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                     have q89 := fun (q84 : Tropic.Cmp q5 q22 q2 q6) => have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ (@Tropic.Mag.plus q5 q16 q22 _ q27 _
                                                       (@Tropic.Mag.plus q5 q16 q22 _ (@Tropic.Mag.weak q5 q16 q22 q22 q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl)
                                                       (Tropic.Step.cost_ub _ _ q37) q30 (Tropic.Mag.rootMark q5 q22)) _ (@Tropic.Mag.weak q5 q16 q22 q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q84 (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.rootMark q5 q22)))) (@Tropic.checked q5 q16 _ 15 rfl rfl) :);
                                                       have q86 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q26) _ q86 :);
                                                       have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q37 q10 _ q87
                                                       (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
                                                     have q90 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q89
                                                     have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q90 2
                                                     have q95 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q47)
                                                     have q97 := fun (q82 : ¬Tropic.Cmp q5 q22 q2 q15) => have q92 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q82 :);
                                                       have q93 := (Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.spot (Nat.pow 15 4)) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q83) _ q93 :);
                                                       (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 4)))) q94 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q95 :)
                                                     have q98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
                                                     have q113 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q11 _
                                                       (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
                                                     have q115 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Mag.rootMark q5 q2)
                                                     have q116 := Tropic.Mag.ofUnit _ _ q2 _ q26
                                                     have q128 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 8)))))) 15 rfl rfl
                                                     have q136 := fun (q134 : Tropic.Good q5 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
                                                       (Tropic.Step.sign_zero _ _ q134 q43)
                                                     have q140 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q26)
                                                     have q141 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl)
                                                     have q143 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                                                     have q145 := fun (q1 : ¬(Grow q2 (Scale.R.val (peak H)) 1 ∧ Grow (Scale.R.val (peak H)) q2 1)) => have q130 := (fun (q70 : Tropic.Promo q5 true q15 q11) =>
                                                       have q99 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) q98 :); have q100 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) _ _
                                                       (@Tropic.spot_intro q5 q16 9 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q11) q99 (Tropic.Mag.twoMark q5 q11) :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q5 q16 q11 _
                                                       (@Tropic.Mag.weak q5 q16 q11 q22 q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Classical.byContradiction q97)
                                                       (Tropic.Step.cmp_link _ q22 _ _ q48 q10) (Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.weak q5 q16 q11 q22 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q11 _
                                                       (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) q98 (Tropic.Mag.twoMark q5 q11))) :); have q102 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.plus _ _ _ _ q81 _ q80) _ q101 :); have q104 := (fun (q79 : ¬Tropic.Cmp q5 q11 q2 q6) => have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q79 q10 _ q102 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                                       have q106 := (fun (q78 : Tropic.Cmp q5 q2 q11 q6) => have q105 := (@And.intro (Grow q2 (Scale.R.val (peak H)) 1) (Grow (Scale.R.val (peak H)) q2 1) q78
                                                       (Classical.byContradiction q104) :); (q1 q105 :) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 _ (@Tropic.Mag.weak q5 q16 _ _ q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl)
                                                       (@Scale.R.mod H _) q99 (@Tropic.Mag.leftMark q5 _ _ q2 q72)) (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q109 := (fun (q71 : ¬Tropic.Cmp q5 (Scale.v H) q2 q6) =>
                                                       have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q71 q10 _ q76
                                                       (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q107) :) :); have q110 := (Tropic.Op.impApp _ _ (@Scale.res_approx H q2)
                                                       (Classical.byContradiction q109) :); have q111 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v H) q6 q12) (@Iff.refl _) q110 :); have q119 := (fun (q114 : Tropic.Cmp q5 q22 q11 q2) =>
                                                       have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q115) _ (@Tropic.Mag.plus q5 q16 q2 _ (@Tropic.Mag.weak q5 q16 q2 q22 q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
                                                       (@Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q16 q2 q22 q11 _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q114 q99
                                                       (@Tropic.Mag.twoMark q5 q2))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 _ q117 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
                                                       have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q119 :); have q124 := (fun (q112 : ¬Tropic.Promo q5 false q11 q12) =>
                                                       have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q112 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 15 3))) q120 (Tropic.Pack.spot (Nat.pow 15 0)) q121 :); (Tropic.Lin.finish q5 q16 true q11 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q122) 0
                                                       (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q70) :) :); have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :);
                                                       have q126 := (Tropic.Mag.strong _ _ (Scale.v H) _ _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q106 q10 :);
                                                       have q127 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q125 q99 (Tropic.Mag.twoMark q5 (Scale.v H)) :);
                                                       have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q111 (Tropic.Step.cmp_link _ q22 _ _ q125 q99) _
                                                       (Tropic.Mag.plus _ _ _ _ q126 _ q127) q128 :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q11 15 rfl rfl) q130 :);
                                                       have q138 := (fun (q61 : ¬Tropic.Promo q5 true q15 q12) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q61 :);
                                                       have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q132 :);
                                                       (Tropic.Lin.finish q5 q16 true q15 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q133) 0
                                                       (@Tropic.checked q5 q16 _ 15 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :); have q142 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.plus _ _ _ _ q140 _ q141) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q22 q13 _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 (Tropic.Mag.twoMark q5 (Scale.v H))) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q22 q2 _
                                                       (Tropic.spot_intro q5 q16 3 q2 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q22 _ _ q48 q10)
                                                       (Tropic.Mag.twoMark q5 (Scale.v H))) _ (@Tropic.Mag.weak q5 q16 _ q22 q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) q139 q98
                                                       (Tropic.Mag.twoMark q5 (Scale.v H))))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 15 rfl rfl) q60
                                                       (Tropic.Step.cmp_link _ q22 _ _ q139 q98) _ q142 q143 :); (Tropic.Mag.finish _ _ q144 :)
                                                     exact Classical.byContradiction q145)) (by 
                              (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _ _ _ _ _ _
                               let q2 := Q 0
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Tropic.Step.one q5
                               have q9 := fun (q7 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q7)
                               have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                               have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                               have q14 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13)
                               have q17 := fun (q15 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                                 (Tropic.Step.of_zero q5 q2 true q15)
                               have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509000000) }) 1 q2 7 rfl rfl
                               have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509000000) }) 2
                                 (Tropic.Step.cost q5 q2) 7 rfl rfl
                               have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v polish) q2)
                               have q21 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q18 _ _ q19 (Tropic.Step.cost_lb q5 q2) q17 q20
                               have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q2 _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) _ q21
                               have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q22
                               have q25 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509000000 rfl
                               have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509000000) q6) (@Iff.refl _) (Q_gap q25)
                               have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509000000) }) 3
                                 (Q 509000000) 7 rfl rfl
                               have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509000000) }) 0 q6 7 rfl rfl
                               have q29 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v polish) q2)
                               have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q28 (And.right (QS_cmp 509000000)) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.leftMark _ _ _ _ q29)
                               have q31 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509000000) }) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 7 3))))) 7 rfl rfl
                               have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q27 q26 q14 _ q30 q31
                               have q34 := fun (q1 : ¬(0 ≤ q2 ∧ Scale.Mod polish q2)) => have q11 := (fun (q3 : Tropic.Cmp q5 (Scale.v polish) q2 q6) => have q10 := (@And.intro (0 ≤ q2) (Scale.Mod polish q2)
                                 (Classical.byContradiction q9) q3 :); (q1 q10 :) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 7 rfl rfl) q11 q14 _ q23
                                 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q32) :)
                               exact Classical.byContradiction q34)) (trans polish (by (set_option backward.isDefEq.respectTransparency false in
                                                                                        rename_i qi1 _ _ _ _ _ _
                                                                                        have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                        have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509000000) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                                        have q6 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                                        have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v locPrice)
                                                                                          fun h => Q 509000000) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                                                        have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v locPrice)
                                                                                          fun h => Q 509000000) }) 1 (Scale.v locPrice) 5 rfl rfl
                                                                                        have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v polish) (Q 100))
                                                                                        have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v locPrice) fun h =>
                                                                                          Q 509000000) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                                        have q14 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509000000 rfl
                                                                                        have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 100) (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q14)
                                                                                        have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                          (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                                                        have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v locPrice)
                                                                                          fun h => Q 509000000) }) 2 (Q 509000000) 5 rfl rfl
                                                                                        have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v locPrice) fun h =>
                                                                                          Q 509000000) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                                                        have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                                                        have q21 := fun (q1 : ¬locPrice ≤ polish) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v polish) (Scale.v locPrice) (Tropic.Step.one q4) q1 :);
                                                                                          have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (QS_cmp 100)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                                          have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                                                        exact Classical.byContradiction q21)) (by 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 _ _ _ _ _ _
                                                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999900) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                       have q6 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                       have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v polish) fun h =>
                                                                         Q 509999900) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                                       have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v polish) fun h =>
                                                                         Q 509999900) }) 1 (Scale.v polish) 5 rfl rfl
                                                                       have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v locTier) (Q 509000000))
                                                                       have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v polish) fun h => Q 509999900) })
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                       have q14 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509999900 rfl
                                                                       have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509000000) (Q 509999900) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q14)
                                                                       have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                         (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                                       have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v polish) fun h =>
                                                                         Q 509999900) }) 2 (Q 509999900) 5 rfl rfl
                                                                       have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v polish) fun h => Q 509999900) })
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                                       have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                                       have q21 := fun (q1 : ¬polish ≤ locTier) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v locTier) (Scale.v polish) (Tropic.Step.one q4) q1 :);
                                                                         have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (QS_cmp 509000000)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                         have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                                       exact Classical.byContradiction q21)))
  let Y (i : I) : (room Ω wt).Ray := ⟨fun w => Z (ipair i w), by exact fun I_1 => plot_fun fun J r x a => Plot.app (lz J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω) i) J) ‹Plot x›))⟩
  have c (i) : (Y i).ZBox maxRad := fun _ => b _
  refine ⟨W,ok,wt,m,Y,p,by unfold Y; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_mk J) (plot_fun fun J_1 r x_1 a => Plot.app (lz J_1) (Transfer.Prog.plot_read
                             ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
                             ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))))
                             (plot_proof fun i I_2 => plot_fun fun J r x_1 a => Plot.app (lz J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                             (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I
                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) Ω)
                             (x i)) J) ‹Plot x_1›))),c,fun _ _ _ => safe ..,fun i =>
    ⟨(box i).whole (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 maxRad
                        have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))
                        let q6 := Tropic.Step.zero q3
                        have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                        have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                        have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                        have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507400000))) (hnatCast (QN 507400000)) (Cash.NSARules.int_nat (QN 507400000))
                        have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                          (Tropic.X.NF.setup q3)))
                        have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                        have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507400000)) (hintCast (hnatCast (QN 507400000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                          (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                          (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast
                          (QN 507400000))) q12
                        have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                          (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))) false (hnatCast (QN 507400000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                          (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (hnatCast (QN 507400000)))
                          (Cash.NSARules.nat_nonneg (QN 507400000))
                        have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                          (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                        have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000))))) q4 q17
                        exact Classical.byContradiction (fun (q1 : ¬0 ≤ maxRad) => q1 q18))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1 _ _ _ _ _ _
                                                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                  let q4 := QN 507400000
                                                                                                  let q5 : (Hy ℝ) := hnatCast q4
                                                                                                  let q6 : (Hy ℝ) := hintCast (hnatCast q4)
                                                                                                  let q7 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                  let q8 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q7
                                                                                                  have q9 := Tropic.X.D.good q3 true q6 false q5 q8 (Tropic.X.NF.atom q3 q5) (Cash.NSARules.nat_nonneg q4)
                                                                                                  have q10 := Tropic.Op.aliasEq q3 q6 q5 (Cash.NSARules.int_nat q4)
                                                                                                  have q11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) q7
                                                                                                  have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                                                                  have q13 := Tropic.X.NF.scale q3 q5 q6 q8 q8 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 q5) q12
                                                                                                  let q14 := Q 507400000
                                                                                                  let q16 := Tropic.Step.two q3
                                                                                                  have q17 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 509000000 rfl
                                                                                                  let q18 := Q 509000000
                                                                                                  let q19 := Tropic.Step.one q3
                                                                                                  have q20 := @Iff.mp _ (¬Tropic.Cmp q3 q14 q18 q19) (@Iff.refl _) (Q_gap q17)
                                                                                                  let q21 := Scale.v (QS 509000000)
                                                                                                  have q22 := Tropic.Step.cmp_link q3 q21 q18 q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                                  have q25 := fun (q23 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q3 true true q14) (Tropic.Op.ltNot q3
                                                                                                    (Tropic.Step.zero q3) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q14 true q23)
                                                                                                  let q26 := Tropic.Step.cost q3 q21
                                                                                                  let q27 := Scale.R.val (Scale.res G (Scale.v polish))
                                                                                                  let q28 := Scale.v polish - q27
                                                                                                  let q29 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q26) (Tropic.fork q3 1
                                                                                                                                     (fun h => Tropic.Step.cost q3 q27) fun h => q27)) (Tropic.fork q3 3 (fun h => q21) (Tropic.fork q3 4
                                                                                                                                     (fun h => q19) fun h => q14))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 q14)
                                                                                                    (Tropic.fork q3 7 (fun h => q6) fun h => q5)) (Tropic.fork q3 9 (fun h => q18) (Tropic.fork q3 10 (fun h => Q 510000000) fun h => q28))) }
                                                                                                  have q30 := Tropic.spot_intro q3 q29 6 (Tropic.Step.cost q3 q14) 11 rfl rfl
                                                                                                  let q31 := Tropic.Mag.join q3 (Tropic.Mag.join q3 q16 q27) q14
                                                                                                  have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q31)
                                                                                                  have q33 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q3 q14) q25
                                                                                                    (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                                  have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ q14 _ (@Tropic.spot_intro q3 _ 6 _ 11 rfl rfl)
                                                                                                    (@Tropic.Mag.rightMark q3 _ _ q14 (@Tropic.Mag.rootMark q3 _))) _ q33
                                                                                                  have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 4 q19 11 rfl rfl))) _ q34
                                                                                                  have q36 := @Iff.mp _ (¬Tropic.Cmp q3 q16 q14 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                  have q37 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                                                                  have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) q36 q22 _ q35 q37
                                                                                                  have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                  have q40 := Tropic.Mag.marked _ _ _ _ _ q30 (@Tropic.Mag.rightMark q3 q31 _ q14 (Tropic.Mag.rootMark q3 q31))
                                                                                                  have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q39) _ q40
                                                                                                  have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q7
                                                                                                  have q58 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q29 1 _ 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
                                                                                                  have q61 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q39)
                                                                                                  have q64 := fun (q62 : Tropic.Good q3 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
                                                                                                  have q68 := @Iff.mp _ (¬Tropic.Cmp q3 q16 q18 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                  have q69 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) 11 rfl rfl
                                                                                                  have q71 := fun (q60 : Tropic.Cmp q3 q16 q26 q19) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) q60 q64 (Tropic.Mag.rootMark q3 q16) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q65) (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                    have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                    (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20) q66 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) q68 q22 _ q67 q69 :);
                                                                                                    (Tropic.Mag.finish _ _ q70 :)
                                                                                                  have q73 := Tropic.spot_intro q3 q29 10 (Q 510000000) 11 rfl rfl
                                                                                                  have q74 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                                                  have q75 := @Iff.mp _ (¬Tropic.Cmp q3 q18 (Q 510000000) q19) (@Iff.refl _) (Q_gap q74)
                                                                                                  have q76 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                                                                    (@Tropic.Mag.rightMark q3 _ q16 _ (@Tropic.Mag.rootMark q3 _))
                                                                                                  have q77 := @Iff.mp _ (¬Tropic.Cmp q3 q16 (Q 510000000) q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                  have q78 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                                                                                  have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q77 q22 _ q76 q78
                                                                                                  have q81 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q16 q18) (Scale.v G))
                                                                                                  have q82 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                                                                    (Tropic.Mag.rightMark _ _ _ _ q81)
                                                                                                  have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q77 q22 _ q82 q78
                                                                                                  have q84 := Tropic.Mag.joinOut _ _ _ _ q83 (@Tropic.Mag.forceOut q3 q29 _ q18 q19 _
                                                                                                    (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q75 q22 _ q82 q78)
                                                                                                  have q87 := fun (q80 : ¬Tropic.Cmp q3 (Scale.v G) q21 q19) => have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q80 q22 _ (@Tropic.Mag.weak q3 q29 _ q18 q21 _
                                                                                                    (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q19 _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                                                                    (@Tropic.Step.cmp_link q3 q16 q26 q21 (Tropic.Step.cost_ub _ _ q71) q64) (@Tropic.Mag.rightMark q3 _ q16 q18
                                                                                                    (@Tropic.Mag.leftMark q3 _ _ _ q81))) (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q85) :)
                                                                                                  have q88 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.v polish)) (Classical.byContradiction q87)
                                                                                                  have q89 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q19 q28) (@Iff.refl _) q88
                                                                                                  have q90 := Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q71) q64
                                                                                                  let q91 := Tropic.Mag.join q3 q16 (Scale.v G)
                                                                                                  have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q91)
                                                                                                  have q93 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl)
                                                                                                    (Tropic.Step.cost_ub _ _ q71) q64 q92
                                                                                                  have q98 := fun (q72 : Tropic.Cmp q3 q16 q21 q28) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q3 q29 11 q28 11 rfl rfl) q72 q90 q92 :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q29 _ _
                                                                                                    (@Tropic.Mag.ofUnit q3 q29 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.scaleLB q3 q29 _ q21 _
                                                                                                    (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 11 q28 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) q89
                                                                                                    (Tropic.Step.cmp_link _ _ _ _ q72 q90) _ q95 (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q96) :)
                                                                                                  let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                  have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  let q101 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q21 1 (@Cash.Proof.eps
                                                                                                    (Hy ℝ) (Tropic.X.NF.setup q3)))
                                                                                                  have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q101
                                                                                                  have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q100 q102
                                                                                                  have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q21 q27) (Tropic.X.NF.atom q3 q21) (Tropic.X.NF.atom q3 q27) q103
                                                                                                  let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q99
                                                                                                  have q106 := Tropic.X.D.small q3 false q21 false q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q101 q105) q104 q98
                                                                                                  let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q99
                                                                                                  have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q110 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q3) q101 q105 q107 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q101 q109 q102
                                                                                                  have q113 := fun (q59 : ¬Tropic.Cmp q3 q16 q21 q27) => have q108 := (Tropic.X.D.small q3 false q21 false q27 q107
                                                                                                    (Tropic.X.NF.atom q3 q27) q59 :); have q111 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q108 q106 q110)
                                                                                                    (Tropic.X.NF.atom q3 q21) :); (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q71) q64 q111 :)
                                                                                                  have q114 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q90
                                                                                                  have q115 := Tropic.spot_intro q3 q29 1 (Tropic.Step.cost q3 q27) 11 rfl rfl
                                                                                                  have q116 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 2 q27 11 rfl rfl) _ _ q115 (Tropic.Step.cost_lb q3 q27) q114
                                                                                                    (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                                  have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q116) _ (@Tropic.Mag.plus q3 q29 q31 _
                                                                                                    (@Tropic.Mag.weak q3 q29 q31 q16 q26 _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) q21 _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl)
                                                                                                    (Tropic.Step.cost_ub _ _ q71) q64 (Tropic.Mag.leftMark _ _ _ _ q32)) _ (@Tropic.Mag.weak q3 q29 q31 q16 q21 _
                                                                                                    (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q27 _ (Tropic.spot_intro q3 q29 2 q27 11 rfl rfl) (Classical.byContradiction q113) q90
                                                                                                    (Tropic.Mag.leftMark _ _ _ _ q32)))
                                                                                                  have q118 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ q117 (@Tropic.checked q3 q29 _ 11 rfl
                                                                                                    (@Eq.refl Bool true))
                                                                                                  have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                    (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20) q118
                                                                                                  have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) q20 q22 _ q119 q69
                                                                                                  let q123 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                  let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q123
                                                                                                  have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q128 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q123) q8 q124
                                                                                                    (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q8 q127 (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q8)
                                                                                                  have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 q14) (Tropic.X.NF.atom q3 q5) (Tropic.X.NF.atom q3 q14) q128
                                                                                                  have q130 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q14) (@QN_cast _))
                                                                                                  have q131 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                  have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q127 q50 q131
                                                                                                  have q133 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q129 q130) q132
                                                                                                  have q134 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q51
                                                                                                  have q135 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q3) q124 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q123)
                                                                                                    (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q51 q127 q134
                                                                                                  have q141 := fun (q1 : ¬Grow (Scale.R.val (peak G)) (hintCast maxRad) 1) => have q45 := (fun (q42 : ¬Tropic.Cmp q3 q16 q6 q5) =>
                                                                                                    have q43 := (Tropic.X.D.small q3 false q6 false q5 q8 (Tropic.X.NF.atom q3 q5) q42 :); (@Tropic.Step.cmp_z.{0} q3 q27 q6 q19 q1
                                                                                                    (Tropic.X.D.donePos q3 false q6 q8 q43 q13) :) :); have q46 := (Tropic.Mag.weak q3 q29 q31 q16 q6 (Tropic.Pack.spot (Nat.pow 11 7))
                                                                                                    (Tropic.spot_intro q3 q29 7 q6 11 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q3 q29 8 q5 11 rfl rfl)
                                                                                                    (Classical.byContradiction q45) (Tropic.Step.cmp_z q3 q27 q6 q19 q1) (Tropic.Mag.leftMark _ _ _ _ q32) :); have q54 := (fun
                                                                                                    (q47 : Tropic.Good q3 false false q5) => have q49 := (Tropic.X.D.good q3 true q6 true q5 q8 (Tropic.X.NF.atom q3 q5)
                                                                                                    (Tropic.Step.of_zero q3 q5 true q47) :); have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate q3 true q6 q8 q51 q49 q50) q13 q48 :);
                                                                                                    have q53 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q9 q13) q52 :); (Tropic.Step.cmp_z q3 q27 q6 q19 q1 q53 :) :);
                                                                                                    have q122 := (fun (q15 : Tropic.Cmp q3 q16 q5 q14) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 8 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) q15 q54 (Tropic.Mag.leftMark _ _ _ _ q32) :);
                                                                                                    have q56 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q46 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 7 q6 11 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q41 _ q56)
                                                                                                    (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :); have q121 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                    (Tropic.Mag.joinOut _ _ _ _ q38 q57) q120 :); (Tropic.Mag.finish _ _ q121 :) :); have q125 := (Tropic.X.D.small q3 true q5 true q14 q124
                                                                                                    (Tropic.X.NF.atom q3 q14) q122 :); have q136 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q125 q126) q133 q135 :);
                                                                                                    have q137 := (Tropic.X.D.doneNeg _ _ _ _ _ q136 (Tropic.X.NF.atom q3 q5) q48 :); have q138 := (Tropic.X.D.good q3 true q6 true q5 q8
                                                                                                    (Tropic.X.NF.atom q3 q5) q137 :); have q139 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q138 q50) q13 q48 :);
                                                                                                    have q140 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q9 q13) q139 :); (Tropic.Step.cmp_z q3 q27 q6 q19 q1 q140 :)
                                                                                                  exact Classical.byContradiction q141)),
      (c i).whole (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 maxRad
                       have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))
                       let q6 := Tropic.Step.zero q3
                       have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                       have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                       have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                       have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507400000))) (hnatCast (QN 507400000)) (Cash.NSARules.int_nat (QN 507400000))
                       have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                         (Tropic.X.NF.setup q3)))
                       have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                       have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507400000)) (hintCast (hnatCast (QN 507400000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                         (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast
                         (QN 507400000))) q12
                       have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                         (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000)))) false (hnatCast (QN 507400000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                         (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (hnatCast (QN 507400000)))
                         (Cash.NSARules.nat_nonneg (QN 507400000))
                       have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507400000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                         (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                       have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507400000))))) q4 q17
                       exact Classical.byContradiction (fun (q1 : ¬0 ≤ maxRad) => q1 q18))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 rename_i qi1 _ _ _ _ _
                                                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                 let q4 := QN 507400000
                                                                                                 let q5 : (Hy ℝ) := hnatCast q4
                                                                                                 let q6 : (Hy ℝ) := hintCast (hnatCast q4)
                                                                                                 let q7 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                 let q8 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q7
                                                                                                 have q9 := Tropic.X.D.good q3 true q6 false q5 q8 (Tropic.X.NF.atom q3 q5) (Cash.NSARules.nat_nonneg q4)
                                                                                                 have q10 := Tropic.Op.aliasEq q3 q6 q5 (Cash.NSARules.int_nat q4)
                                                                                                 have q11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) q7
                                                                                                 have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                                                                 have q13 := Tropic.X.NF.scale q3 q5 q6 q8 q8 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 q5) q12
                                                                                                 let q14 := Q 507400000
                                                                                                 let q16 := Tropic.Step.two q3
                                                                                                 have q17 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 509000000 rfl
                                                                                                 let q18 := Q 509000000
                                                                                                 let q19 := Tropic.Step.one q3
                                                                                                 have q20 := @Iff.mp _ (¬Tropic.Cmp q3 q14 q18 q19) (@Iff.refl _) (Q_gap q17)
                                                                                                 let q21 := Scale.v (QS 509000000)
                                                                                                 have q22 := Tropic.Step.cmp_link q3 q21 q18 q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                                 have q25 := fun (q23 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q3 true true q14) (Tropic.Op.ltNot q3
                                                                                                   (Tropic.Step.zero q3) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q14 true q23)
                                                                                                 let q26 := Tropic.Step.cost q3 q21
                                                                                                 let q27 := Scale.R.val (Scale.res H (Scale.v polish))
                                                                                                 let q28 := Scale.v polish - q27
                                                                                                 let q29 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q26) (Tropic.fork q3 1
                                                                                                                                    (fun h => Tropic.Step.cost q3 q27) fun h => q27)) (Tropic.fork q3 3 (fun h => q21) (Tropic.fork q3 4
                                                                                                                                    (fun h => q19) fun h => q14))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 q14)
                                                                                                   (Tropic.fork q3 7 (fun h => q6) fun h => q5)) (Tropic.fork q3 9 (fun h => q18) (Tropic.fork q3 10 (fun h => Q 510000000) fun h => q28))) }
                                                                                                 have q30 := Tropic.spot_intro q3 q29 6 (Tropic.Step.cost q3 q14) 11 rfl rfl
                                                                                                 let q31 := Tropic.Mag.join q3 (Tropic.Mag.join q3 q16 q27) q14
                                                                                                 have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q31)
                                                                                                 have q33 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q3 q14) q25
                                                                                                   (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                                 have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ q14 _ (@Tropic.spot_intro q3 _ 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q14
                                                                                                   (@Tropic.Mag.rootMark q3 _))) _ q33
                                                                                                 have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 4 q19 11 rfl rfl))) _ q34
                                                                                                 have q36 := @Iff.mp _ (¬Tropic.Cmp q3 q16 q14 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                 have q37 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                                                                 have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) q36 q22 _ q35 q37
                                                                                                 have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                 have q40 := Tropic.Mag.marked _ _ _ _ _ q30 (@Tropic.Mag.rightMark q3 q31 _ q14 (Tropic.Mag.rootMark q3 q31))
                                                                                                 have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q39) _ q40
                                                                                                 have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                 have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                 let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q7
                                                                                                 have q58 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q29 1 _ 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
                                                                                                 have q61 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q39)
                                                                                                 have q64 := fun (q62 : Tropic.Good q3 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
                                                                                                 have q68 := @Iff.mp _ (¬Tropic.Cmp q3 q16 q18 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                 have q69 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) 11 rfl rfl
                                                                                                 have q71 := fun (q60 : Tropic.Cmp q3 q16 q26 q19) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) q60 q64 (Tropic.Mag.rootMark q3 q16) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                   (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q65) (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                   have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                   (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20) q66 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                   (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) q68 q22 _ q67 q69 :);
                                                                                                   (Tropic.Mag.finish _ _ q70 :)
                                                                                                 have q73 := Tropic.spot_intro q3 q29 10 (Q 510000000) 11 rfl rfl
                                                                                                 have q74 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                                                 have q75 := @Iff.mp _ (¬Tropic.Cmp q3 q18 (Q 510000000) q19) (@Iff.refl _) (Q_gap q74)
                                                                                                 have q76 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                                                                   (@Tropic.Mag.rightMark q3 _ q16 _ (@Tropic.Mag.rootMark q3 _))
                                                                                                 have q77 := @Iff.mp _ (¬Tropic.Cmp q3 q16 (Q 510000000) q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                 have q78 := Tropic.checked q3 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                                                                                 have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q77 q22 _ q76 q78
                                                                                                 have q81 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q16 q18) (Scale.v H))
                                                                                                 have q82 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                                                                   (Tropic.Mag.rightMark _ _ _ _ q81)
                                                                                                 have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q77 q22 _ q82 q78
                                                                                                 have q84 := Tropic.Mag.joinOut _ _ _ _ q83 (@Tropic.Mag.forceOut q3 q29 _ q18 q19 _
                                                                                                   (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ q73 q75 q22 _ q82 q78)
                                                                                                 have q87 := fun (q80 : ¬Tropic.Cmp q3 (Scale.v H) q21 q19) => have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                   (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q80 q22 _ (@Tropic.Mag.weak q3 q29 _ q18 q21 _
                                                                                                   (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q19 _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                                                                   (@Tropic.Step.cmp_link q3 q16 q26 q21 (Tropic.Step.cost_ub _ _ q71) q64) (@Tropic.Mag.rightMark q3 _ q16 q18
                                                                                                   (@Tropic.Mag.leftMark q3 _ _ _ q81))) (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q85) :)
                                                                                                 have q88 := Tropic.Op.impApp _ _ (@Scale.res_approx H (Scale.v polish)) (Classical.byContradiction q87)
                                                                                                 have q89 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v H) q19 q28) (@Iff.refl _) q88
                                                                                                 have q90 := Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q71) q64
                                                                                                 let q91 := Tropic.Mag.join q3 q16 (Scale.v H)
                                                                                                 have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q91)
                                                                                                 have q93 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl)
                                                                                                   (Tropic.Step.cost_ub _ _ q71) q64 q92
                                                                                                 have q98 := fun (q72 : Tropic.Cmp q3 q16 q21 q28) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 11 q28 11 rfl rfl) q72 q90 q92 :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q29 _ _
                                                                                                   (@Tropic.Mag.ofUnit q3 q29 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.scaleLB q3 q29 _ q21 _
                                                                                                   (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                   (Tropic.spot_intro q3 q29 11 q28 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) q89 (Tropic.Step.cmp_link _ _ _ _ q72 q90) _ q95
                                                                                                   (@Tropic.checked q3 q29 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q96) :)
                                                                                                 let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                 have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                 let q101 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q21 1 (@Cash.Proof.eps
                                                                                                   (Hy ℝ) (Tropic.X.NF.setup q3)))
                                                                                                 have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q101
                                                                                                 have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q100 q102
                                                                                                 have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q21 q27) (Tropic.X.NF.atom q3 q21) (Tropic.X.NF.atom q3 q27) q103
                                                                                                 let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q99
                                                                                                 have q106 := Tropic.X.D.small q3 false q21 false q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q101 q105) q104 q98
                                                                                                 let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q99
                                                                                                 have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                 have q110 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q3) q101 q105 q107 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q101 q109 q102
                                                                                                 have q113 := fun (q59 : ¬Tropic.Cmp q3 q16 q21 q27) => have q108 := (Tropic.X.D.small q3 false q21 false q27 q107
                                                                                                   (Tropic.X.NF.atom q3 q27) q59 :); have q111 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q108 q106 q110)
                                                                                                   (Tropic.X.NF.atom q3 q21) :); (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q71) q64 q111 :)
                                                                                                 have q114 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q90
                                                                                                 have q115 := Tropic.spot_intro q3 q29 1 (Tropic.Step.cost q3 q27) 11 rfl rfl
                                                                                                 have q116 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q29 2 q27 11 rfl rfl) _ _ q115 (Tropic.Step.cost_lb q3 q27) q114
                                                                                                   (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                                 have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q116) _ (@Tropic.Mag.plus q3 q29 q31 _
                                                                                                   (@Tropic.Mag.weak q3 q29 q31 q16 q26 _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) q21 _ (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl)
                                                                                                   (Tropic.Step.cost_ub _ _ q71) q64 (Tropic.Mag.leftMark _ _ _ _ q32)) _ (@Tropic.Mag.weak q3 q29 q31 q16 q21 _
                                                                                                   (Tropic.spot_intro q3 q29 3 q21 11 rfl rfl) q27 _ (Tropic.spot_intro q3 q29 2 q27 11 rfl rfl) (Classical.byContradiction q113) q90
                                                                                                   (Tropic.Mag.leftMark _ _ _ _ q32)))
                                                                                                 have q118 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q29 0 q26 11 rfl rfl) _ q117 (@Tropic.checked q3 q29 _ 11 rfl
                                                                                                   (@Eq.refl Bool true))
                                                                                                 have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl)
                                                                                                   (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20) q118
                                                                                                 have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 9 q18 11 rfl rfl) q20 q22 _ q119 q69
                                                                                                 let q123 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                 let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q123
                                                                                                 have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                 have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                 have q128 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q123) q8 q124
                                                                                                   (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q8 q127 (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q8)
                                                                                                 have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 q14) (Tropic.X.NF.atom q3 q5) (Tropic.X.NF.atom q3 q14) q128
                                                                                                 have q130 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q14) (@QN_cast _))
                                                                                                 have q131 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                                 have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q127 q50 q131
                                                                                                 have q133 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q129 q130) q132
                                                                                                 have q134 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q51
                                                                                                 have q135 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q3) q124 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q123)
                                                                                                   (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) q51 q127 q134
                                                                                                 have q141 := fun (q1 : ¬Grow (Scale.R.val (peak H)) (hintCast maxRad) 1) => have q45 := (fun (q42 : ¬Tropic.Cmp q3 q16 q6 q5) =>
                                                                                                   have q43 := (Tropic.X.D.small q3 false q6 false q5 q8 (Tropic.X.NF.atom q3 q5) q42 :); (@Tropic.Step.cmp_z.{0} q3 q27 q6 q19 q1
                                                                                                   (Tropic.X.D.donePos q3 false q6 q8 q43 q13) :) :); have q46 := (Tropic.Mag.weak q3 q29 q31 q16 q6 (Tropic.Pack.spot (Nat.pow 11 7))
                                                                                                   (Tropic.spot_intro q3 q29 7 q6 11 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q3 q29 8 q5 11 rfl rfl)
                                                                                                   (Classical.byContradiction q45) (Tropic.Step.cmp_z q3 q27 q6 q19 q1) (Tropic.Mag.leftMark _ _ _ _ q32) :); have q54 := (fun
                                                                                                   (q47 : Tropic.Good q3 false false q5) => have q49 := (Tropic.X.D.good q3 true q6 true q5 q8 (Tropic.X.NF.atom q3 q5)
                                                                                                   (Tropic.Step.of_zero q3 q5 true q47) :); have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate q3 true q6 q8 q51 q49 q50) q13 q48 :);
                                                                                                   have q53 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q9 q13) q52 :); (Tropic.Step.cmp_z q3 q27 q6 q19 q1 q53 :) :);
                                                                                                   have q122 := (fun (q15 : Tropic.Cmp q3 q16 q5 q14) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 8 q5 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 5 q14 11 rfl rfl) q15 q54 (Tropic.Mag.leftMark _ _ _ _ q32) :); have q56 := (Tropic.Mag.plus _ _ _ _ q33 _
                                                                                                   (Tropic.Mag.plus _ _ _ _ q46 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 4 q19 11 rfl rfl) _ _
                                                                                                   (Tropic.spot_intro q3 q29 7 q6 11 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q41 _ q56) (@Tropic.checked q3 q29 _ 11 rfl
                                                                                                   (@Eq.refl Bool true)) :); have q121 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q57) q120 :);
                                                                                                   (Tropic.Mag.finish _ _ q121 :) :); have q125 := (Tropic.X.D.small q3 true q5 true q14 q124 (Tropic.X.NF.atom q3 q14) q122 :);
                                                                                                   have q136 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q125 q126) q133 q135 :);
                                                                                                   have q137 := (Tropic.X.D.doneNeg _ _ _ _ _ q136 (Tropic.X.NF.atom q3 q5) q48 :); have q138 := (Tropic.X.D.good q3 true q6 true q5 q8
                                                                                                   (Tropic.X.NF.atom q3 q5) q137 :); have q139 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q138 q50) q13 q48 :);
                                                                                                   have q140 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q9 q13) q139 :); (Tropic.Step.cmp_z q3 q27 q6 q19 q1 q140 :)
                                                                                                 exact Classical.byContradiction q141)),?_⟩⟩
  intro t w
  have := step (ipair i w) t
  rw [show ifst (ipair i w) = i by simp,show isnd (ipair i w) = w by simp] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- Move vertically, also lifting pair sums; mirrors since Ladder wires
pull back under sample permutations. -/
theorem carry (v : Carries O P) (st : Stack O V) (big : ¬ledgerD.Tiny V.dim.val)
    (f : Fits Ω) {d : Deck (room Ω pos)} (box : d.Box pathRad) (p : d.Plays) :
    ∃ (W : B.Obj) (ok : W.Sub → Prop) (wt : 0 < W.dim) (e : Deck (room Ω wt)),
      P W ok ∧ e.Box maxRad ∧ e.Plays ∧ e.Safe (fun _ => ok) ∧
      d.Expense e (Q 0) ∧ ∀ g, d.Mirror e g g := by
  classical
  let X (i : Bit ×ᵢ Tok ×ᵢ Tok) : (room Ω pos).Ray :=
    if ifst i = plus then d.tok (ifst (isnd i))
    else d.tok (ifst (isnd i)) + d.tok (isnd (isnd i))
  have xb (i) : (X i).ZBox maxRad := by
    unfold X; split
    · exact (box _).mono (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ _ _ _ _
                              have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 510000000 rfl
                              let q3 := fixed ℝ
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 507400000
                              let q7 := Tropic.Step.one q5
                              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q2)
                              have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                              let q10 := Q 507300000
                              let q12 := Tropic.Step.zero q5
                              have q14 := fun (q11 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q12 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q10 true q11)
                              let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q10) fun h => q6) }
                              have q16 := Tropic.spot_intro q5 q15 2 (Tropic.Step.cost q5 q10) 9 rfl rfl
                              let q17 := Tropic.Step.two q5
                              have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q17 q10)
                              have q19 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q10) q14 (Tropic.Mag.leftMark _ _ _ _ q18)
                              have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                              have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ q20
                              have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q10 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                              have q23 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                              have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) q22 q9 _ q21 q23
                              let q26 : (Hy ℝ) := hintCast (hnatCast (QN 507300000))
                              let q27 : (Hy ℝ) := hintCast (hnatCast (QN 507400000))
                              let q28 : (Hy ℝ) := hnatCast (QN 507300000)
                              have q29 := Tropic.Op.aliasEq q5 q26 q28 (Cash.NSARules.int_nat (QN 507300000))
                              let q30 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q31 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q30
                              have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                              let q33 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30
                              have q34 := Tropic.X.NF.scale q5 q28 q26 q33 q33 0 1 0 0 (@Eq.refl Bool true) q29 (Tropic.X.NF.atom q5 q28) q32
                              let q35 : (Hy ℝ) := hnatCast (QN 507400000)
                              have q36 := Tropic.Op.aliasEq q5 q27 q35 (Cash.NSARules.int_nat (QN 507400000))
                              let q37 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q38 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q37
                              have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
                              let q40 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37
                              have q41 := Tropic.X.NF.scale q5 q35 q27 q40 q40 0 1 0 0 (@Eq.refl Bool true) q36 (Tropic.X.NF.atom q5 q35) q39
                              have q42 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q43 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q33
                              let q44 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q37
                              have q45 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 q33 q40 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q33 q42 q43
                              have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q27) q34 q41 q45
                              let q51 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q10 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q53 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q51
                              let q55 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q51
                              have q56 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 q55
                              let q57 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q44
                              have q58 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33
                              have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q56 q58
                              have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q62 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q61 q43
                              have q63 := Tropic.X.NF.sub q5 q28 q10 (Tropic.Op.sub q5 q28 q10) q33 q53 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q33) (Tropic.Op.subRow q5 q28 q10) (Tropic.X.NF.atom q5 q28)
                                (Tropic.X.NF.atom q5 q10) q62
                              have q64 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q28 q10) (@QN_cast _))
                              have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q66 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              let q67 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30
                              have q68 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q55 q33 q53 q67 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z
                                (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q61 q65 q66
                              have q69 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q63 q64) q68
                              let q70 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q72 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q40
                              let q73 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q70
                              have q74 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q40 q73 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q70) (@Cash.Proof.z (NSA.Obj.El q3)
                                (Tropic.X.NF.setup q5)) q40 q71 q72
                              have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q35 q6) (Tropic.X.NF.atom q5 q35) (Tropic.X.NF.atom q5 q6) q74
                              have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q35 q6) (@QN_cast _))
                              have q77 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q40
                              have q78 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q67 q73
                              let q79 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q40
                              let q80 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73 q67
                              have q81 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q79 q80
                              have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q77 q78 q81
                              have q83 := Tropic.X.D.plus _ _ _ _ _ _ q69 (Tropic.X.D.good _ _ q6 _ _ _ q75 q76) q82
                              have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q61 q42 q66
                              have q85 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73
                              have q86 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73 q67 q33 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q65 q85
                              have q87 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q73
                              have q88 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33 q79 q80 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q73 q73 q84 q86 q87
                              have q93 := @Nat.le_of_ble_eq_true (Nat.succ 507300000) 507400000 rfl
                              have q94 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q6 q7) (@Iff.refl _) (Q_gap q93)
                              have q97 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                              have q100 := fun (q1 : ¬pathRad ≤ maxRad) => have q49 := (fun (q47 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q26 q27)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                                (@Tropic.Step.sign_cover q5 _ q47)) :); have q50 := (Tropic.X.D.good _ _ q6 _ _ _ q46 (Classical.byContradiction q49) :); have q92 := (fun (q25 : ¬Tropic.Cmp q5 q17 q6 q10) =>
                                have q54 := (Tropic.X.D.small q5 true q6 true q10 q53 (Tropic.X.NF.atom q5 q10) q25 :); have q60 := (Tropic.X.D.plus _ _ _ _ _ _ q50 (Tropic.X.D.negate _ _ _ _ _ q54 q52) q59 :);
                                have q89 := (Tropic.X.D.plus q5 true q6 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q57 q33) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q79 q80) q73 q60 q83 q88 :);
                                have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ q89 (Tropic.X.NF.atom q5 q6) q71 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q12 q6) (@And.left _ _ (@Q_large _)) q90 :) :);
                                have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) (Classical.byContradiction q92) (Tropic.Step.cmp_z _ _ _ _ q94)
                                (Tropic.Mag.leftMark _ _ _ _ q18) :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl))) _
                                (@Tropic.Mag.marked q5 q15 _ q10 _ q16 (@Tropic.Mag.rightMark q5 _ q17 q10 q18))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q95) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q6 9 rfl rfl) q94 q9 _ q96 q97 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q98) :)
                              exact Classical.byContradiction q100))
    · exact ((box _).add (box _)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _ _ _ _ _
                                            have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 510000000 rfl
                                            let q3 := fixed ℝ
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Q 507400000
                                            let q7 := Tropic.Step.one q5
                                            have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q2)
                                            have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                            let q10 := Q 507300000
                                            let q12 := Tropic.Step.zero q5
                                            have q14 := fun (q11 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q12 q10) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q5 q10 true q11)
                                            let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q10) fun h => q6) }
                                            have q16 := Tropic.spot_intro q5 q15 2 (Tropic.Step.cost q5 q10) 9 rfl rfl
                                            let q17 := Tropic.Step.two q5
                                            have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q17 q10)
                                            have q19 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q10) q14 (Tropic.Mag.leftMark _ _ _ _ q18)
                                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ q20
                                            have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q10 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have q23 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 9 1))))))) 9 rfl rfl
                                            have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) q22 q9 _ q21 q23
                                            let q26 : (Hy ℝ) := hintCast (pathRad + pathRad)
                                            let q27 : (Hy ℝ) := hintCast (hnatCast (QN 507400000))
                                            let q28 : (Hy ℝ) := hintCast pathRad + hintCast pathRad
                                            let q29 := QN 507300000
                                            let q30 : (Hy ℝ) := hintCast (hnatCast q29)
                                            let q31 : (Hy ℝ) := hnatCast q29
                                            have q32 := Tropic.Op.aliasEq q5 q30 q31 (Cash.NSARules.int_nat q29)
                                            let q33 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                            have q34 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q33
                                            have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
                                            let q36 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q33
                                            have q37 := Tropic.X.NF.scale q5 q31 q30 q36 q36 0 1 0 0 (@Eq.refl Bool true) q32 (Tropic.X.NF.atom q5 q31) q35
                                            have q38 := @Cash.Proof.aLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q33 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                            let q39 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q33
                                            have q40 := Tropic.X.NF.add q5 q30 q30 q28 q36 q36 q39 (@Eq.refl (NSA.Obj.El q3) q28) q37 q37 q38
                                            have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q34 rfl
                                            have q42 := Tropic.Op.aliasEq q5 q26 q28 (Cash.NSARules.int_add pathRad pathRad)
                                            have q43 := Tropic.X.NF.scale q5 q28 q26 q39 q39 0 1 0 0 (@Eq.refl Bool true) q42 q40 q41
                                            let q44 : (Hy ℝ) := hnatCast (QN 507400000)
                                            have q45 := Tropic.Op.aliasEq q5 q27 q44 (Cash.NSARules.int_nat (QN 507400000))
                                            let q46 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q44 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                            have q47 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q46
                                            have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
                                            let q49 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q46
                                            have q50 := Tropic.X.NF.scale q5 q44 q27 q49 q49 0 1 0 0 (@Eq.refl Bool true) q45 (Tropic.X.NF.atom q5 q44) q48
                                            have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q52 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39
                                            let q53 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q46
                                            have q54 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q39 q49 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q39 q51 q52
                                            have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q27) q43 q50 q54
                                            let q60 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q10 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                            have q61 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q60
                                            have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q61 rfl
                                            let q64 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q60
                                            have q65 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q53 q64
                                            let q66 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q64 q53
                                            have q67 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q66 q39
                                            have q68 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q65 q67
                                            have q70 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q71 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q36
                                            have q72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q71
                                            have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q31 q10) (Tropic.X.NF.atom q5 q31) (Tropic.X.NF.atom q5 q10) q72
                                            have q74 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q31 q10) (@QN_cast _))
                                            have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q61 rfl
                                            have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q34 rfl
                                            let q77 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q60
                                            let q78 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q33
                                            have q79 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q77 q78
                                            have q80 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q75 q76 q79
                                            have q81 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q73 q74) q80
                                            let q82 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                            have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q84 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q49
                                            let q85 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q82
                                            have q86 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q49 q85 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q82) (@Cash.Proof.z (NSA.Obj.El q3)
                                              (Tropic.X.NF.setup q5)) q49 q83 q84
                                            have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q44 q6) (Tropic.X.NF.atom q5 q44) (Tropic.X.NF.atom q5 q6) q86
                                            have q88 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q44 q6) (@QN_cast _))
                                            have q89 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q77 q49
                                            have q90 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q78 q85
                                            let q91 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q77 q49
                                            let q92 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q85 q78
                                            have q93 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q91 q92
                                            have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q89 q90 q93
                                            have q95 := Tropic.X.D.plus _ _ _ _ _ _ q81 (Tropic.X.D.good _ _ q6 _ _ _ q87 q88) q94
                                            have q96 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q60 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q97 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                            have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q96 q51 q97
                                            have q99 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q33 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q100 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q85
                                            have q101 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q85 q78 q39 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q85 q99 q100
                                            have q102 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q85
                                            have q103 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q66 q39 q91 q92 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q85 q85 q98 q101 q102
                                            have q108 := @Nat.le_of_ble_eq_true (Nat.succ 507300000) 507400000 rfl
                                            have q109 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q6 q7) (@Iff.refl _) (Q_gap q108)
                                            have q112 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                            have q115 := fun (q1 : ¬pathRad + pathRad ≤ maxRad) => have q58 := (fun (q56 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q26 q27)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                                              (@Tropic.Step.sign_cover q5 _ q56)) :); have q59 := (Tropic.X.D.good _ _ q6 _ _ _ q55 (Classical.byContradiction q58) :); have q107 := (fun (q25 : ¬Tropic.Cmp q5 q17 q6 q10) =>
                                              have q63 := (Tropic.X.D.small q5 true q6 true q10 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60) (Tropic.X.NF.atom q5 q10) q25 :);
                                              have q69 := (Tropic.X.D.plus _ _ _ _ _ _ q59 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q63 q62) q68 :); have q104 := (Tropic.X.D.plus q5 true q6 (@Cash.Proof.node (NSA.Obj.El q3)
                                              (Tropic.X.NF.setup q5) q66 q39) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q91 q92) q85 q69 q95 q103 :); have q105 := (Tropic.X.D.doneNeg _ _ _ _ _ q104
                                              (Tropic.X.NF.atom q5 q6) q83 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q12 q6) (@And.left _ _ (@Q_large _)) q105 :) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q5 q15 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 9 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q109) (Tropic.Mag.leftMark _ _ _ _ q18) :);
                                              have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl))) _
                                              (@Tropic.Mag.marked q5 q15 _ q10 _ q16 (@Tropic.Mag.rightMark q5 _ q17 q10 q18))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q110) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q6 9 rfl rfl) q109 q9 _ q111 q112 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q113) :)
                                            exact Classical.byContradiction q115))
  have : Nonempty (Bit ×ᵢ Tok ×ᵢ Tok) := by
    let t := ipair (readName ∅) plus
    exact ⟨ipair plus (ipair t t)⟩
  obtain ⟨W,ok,wt,m,Y,recip,l,b,safe,step⟩ := vertical v st big
    (fits_bit.prod (fits_tok.prod fits_tok)) f X (by unfold X; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bit J)) (Transfer.Prog.plot_read
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                       (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Tok ×ᵢ Tok)) J) ‹Plot x›))) (legal_auto plus J)) (Plot.app (d.legal J) (Transfer.Prog.plot_read
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                       (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty Tok) Tok) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Tok ×ᵢ Tok)) J) ‹Plot x›))))) (Plot.app (Plot.app (Ray.legal_add J) (Plot.app
      (d.legal J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Tok) Tok) J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Tok ×ᵢ Tok)) J) ‹Plot x›)))))) (Plot.app (d.legal J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Tok) Tok) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
      (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Tok ×ᵢ Tok)) J) ‹Plot x›))))))) xb
  have wire t : (m.cable Ω pos wt).Wire (d.tok t) (Y (ipair plus (ipair t t))) := by
    simpa [X] using step (ipair plus (ipair t t))
  obtain ⟨e,eq,w⟩ := send (Y:=fun t => Y (ipair plus (ipair t t))) (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (Tok ×ᵢ Tok)) plus) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Tok) Tok) J) ‹Plot x›) ‹Plot x›))))) wire
  refine ⟨W,ok,wt,e,recip,?_,w.plays p,?_,w.expense_sums ?_,?_⟩
  · intro t; rw [eq]; exact b _
  · intro t z i; rw [eq]; exact safe ..
  · intro t u
    exact ⟨Y (ipair minus (ipair t u)),by simpa [X] using step (ipair minus (ipair t u))⟩
  · intro g t u h
    exact ((w.duo u).eq (m.pull (w t) g) h.symm).symm

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
