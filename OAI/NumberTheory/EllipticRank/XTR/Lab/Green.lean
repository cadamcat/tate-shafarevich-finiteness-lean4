-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable
public import OAI.NumberTheory.EllipticRank.XTR.Bad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem green_iff {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (a a' b b' c : L) :
    Green a a' b b' c ↔ IsCompl a a' ∧ IsCompl b b' ∧
      a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c) = ⊤ := by
  rw [sup_assoc]
  constructor
  · rintro ⟨x,y,p,h⟩
    refine ⟨x,y,?_⟩
    rw [inf_eq_left.mpr h,sup_comm (a ⊓ b')]
    exact top_unique (x.symm.sup_eq_top.ge.trans (sup_le_sup_left p _))
  rintro ⟨x,y,e⟩
  have u : a ⊓ b' ⊔ a ⊓ b ⊓ c ≤ a :=
    sup_le inf_le_left (inf_le_left.trans inf_le_left)
  have g : a ≤ a ⊓ b' ⊔ a ⊓ b ⊓ c := by
    calc
      _ = (a ⊓ b' ⊔ a ⊓ b ⊓ c ⊔ a') ⊓ a := by rw [sup_comm,e,top_inf_eq]
      _ ≤ _ := by simpa [x.symm.inf_eq_bot] using sup_inf_le_assoc_of_le a' u
  rw [sup_comm] at g
  refine ⟨x,y,g.trans (sup_le_sup_right inf_le_left _),?_⟩
  refine (inf_le_inf g le_rfl).trans ((sup_inf_le_assoc_of_le _
    (inf_le_left.trans inf_le_right)).trans ?_)
  rw [inf_assoc a b',y.symm.inf_eq_bot,inf_bot_eq,sup_bot_eq]
  exact inf_le_right

def stain (a a' b b' c : E.Cut) :=
  E.stat (fun w => bad (a w) (a' w) (b w) (b' w) (c w)) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_bad J) (Plot.app (E.legal_V J) ‹Plot x›)) (Plot.app (Plot.app
                                                              (Cut.legal_val J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a' J)) ‹Plot x›)) (Plot.app (Plot.app (Cut.legal_val J)
                                                              (legal_auto b J)) ‹Plot x›)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b' J)) ‹Plot x›)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto c J)) ‹Plot x›))

theorem go_iff (p : G.R) (a a' b b' c : E.Cut) :
    Go p a a' b b' c ↔ stain a a' b b' c ≺ₐ[p] 1 := by
  let z := a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)
  have e : stain a a' b b' c =
      ((a ⊓ a').dim + (1 - (a ⊔ a').dim)) +
      ((b ⊓ b').dim + (1 - (b ⊔ b').dim)) + (1 - z.dim) := by
    unfold stain z; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), bad (a.val w) (a'.val w) (b.val w) (b'.val w) (c.val w) = Sub.dim (a.val w ⊓ a'.val w) + (dim (E.V w) - Sub.dim (a.val w ⊔ a'.val w)) + (Sub.dim (b.val w ⊓ b'.val w) + (dim
                       (E.V w) - Sub.dim (b.val w ⊔ b'.val w))) + (dim (E.V w) - Sub.dim (a'.val w ⊔ a.val w ⊓ b'.val w ⊔ a.val w ⊓ b.val w ⊓ c.val w)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q20 := fun (q1 : Probe) => have q18 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El E.Ω) (q5 : Plot q4) => have q6 := (Plot.app (@legal_bad G κ C q2) (Plot.app
                          (@legal_V G κ C E q2) q5) :); have q7 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) a q2 :); have q8 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q7) q5 :); have q9 := (@legal_auto _ _ _
                          (@Cut.instAllLegal G κ C E) a' q2 :); have q10 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q9) q5 :); have q11 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) b q2 :); have q12 := (Plot.app (Plot.app
                          (@Cut.legal_val G κ C E q2) q11) q5 :); have q13 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) b' q2 :); have q14 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q13) q5 :); have q15 := (Plot.app (Plot.app
                          (Plot.app (Plot.app q6 q8) q10) q12) q14 :); have q16 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) c q2 :); have q17 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q16) q5 :); (Plot.app q15 q17 :) :);
                          (@plot_fun q1 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i w => bad (a.val w) (a'.val w) (b.val w) (b'.val w) (c.val w)) q18 :)
                        have q21 := Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (a ⊔ a'))
                        have q22 := Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (b ⊔ b'))
                        have q23 := Stat.add (Stat.add (@Cut.stat_dim G κ C E (a ⊓ a')) q21) (Stat.add (@Cut.stat_dim G κ C E (b ⊓ b')) q22)
                        have q24 := Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c))
                        exact Stat.same (eval_stat q20) (Stat.add q23 q24) (id q0))); intro; rfl
  simp only [Go,green_iff,isCompl_iff,disjoint_iff,codisjoint_iff,
    ← wall_inf,← wall_sup,wall_eq_bot,wall_eq_top]
  have h := z.unit; unfold z at e h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.dim (a ⊓ a')
   let q3 := Cut.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)
   let q4 := stain a a' b b' c
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q3 - 1
   let q12 := Tropic.Step.one q9
   let q13 := q2 - 0
   let q14 := Cut.dim (a ⊔ a') - 1
   let q15 := Cut.dim (b ⊓ b') - 0
   let q16 := Cut.dim (b ⊔ b') - 1
   let q17 : (Tropic.Basis q9) := { base := 49, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q4) fun h => q12) (Tropic.fork q9 2 (fun h => q11) (Tropic.fork q9 3 (fun h => q13) fun h => q14)))
                                      (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q15) fun h => q16) (Tropic.fork q9 7 (fun h => Tropic.Step.zero q9) (Tropic.fork q9 8 (fun h => q2) fun h => Cut.dim (a ⊔ a'))))) (Tropic.fork q9 14
     (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Cut.dim (b ⊓ b')) fun h => Cut.dim (b ⊔ b')) (Tropic.fork q9 12 (fun h => q3) (Tropic.fork q9 13 (fun h => 1 - Cut.dim (a ⊔ a')) fun h => q2 + (1 - Cut.dim (a ⊔ a'))))) (Tropic.fork q9 17
     (Tropic.fork q9 15 (fun h => 1 - Cut.dim (b ⊔ b')) (Tropic.fork q9 16 (fun h => Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))) fun h => q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))))) (Tropic.fork q9 18
     (fun h => 1 - q3) (Tropic.fork q9 19 (fun h => q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))) + (1 - q3)) fun h => Tropic.Op.sub q9 q4 (q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim
     (b ⊔ b'))) + (1 - q3)))))) }
   have q18 := Tropic.spot_intro q9 q17 9 (Cut.dim (a ⊔ a')) 49 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ q18 (Tropic.Op.subRow q9 (Cut.dim (a ⊔ a')) q12)
   have q20 := Tropic.spot_intro q9 q17 7 (Tropic.Step.zero q9) 49 rfl rfl
   have q21 := Tropic.spot_intro q9 q17 10 (Cut.dim (b ⊓ b')) 49 rfl rfl
   have q22 := Tropic.Op.subRow q9 (Cut.dim (b ⊓ b')) (Tropic.Step.zero q9)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) _ _ q20 _ _ q21 q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 7 _ 49 rfl rfl) q2 _ (@Tropic.spot_intro q9 _ 8 q2 49 rfl rfl)
     (@Tropic.Op.subRow q9 q2 _))) _ q24
   have q26 := Tropic.spot_intro q9 q17 11 (Cut.dim (b ⊔ b')) 49 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ q26 (Tropic.Op.subRow q9 (Cut.dim (b ⊔ b')) q12)
   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 q11 _ (@Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q3 _
     (@Tropic.spot_intro q9 q17 12 q3 49 rfl rfl) (@Tropic.Op.subRow q9 q3 q12)) _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 13 _ 49 rfl rfl) _ _ q18 q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl)
     (@Tropic.Op.subRow q9 q12 _)))
   have q29 := Tropic.spot_intro q9 q17 15 (1 - Cut.dim (b ⊔ b')) 49 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ q26 _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (Tropic.Op.subRow q9 q12 (Cut.dim (b ⊔ b')))
   have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ q21 _ _ q29 _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) rfl))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q2 _ (@Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 13 _ 49 rfl rfl) _ _
     (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) rfl)) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) _ _
     (@Tropic.spot_intro q9 q17 17 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 18 _ 49 rfl rfl) q3 _ (@Tropic.spot_intro q9 q17 12 q3 49 rfl rfl) q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl)
     (@Tropic.Op.subRow q9 q12 q3))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 18 _ 49 rfl rfl) _ _
     (@Tropic.spot_intro q9 q17 19 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 20 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 19 _ 49 rfl rfl) q4 _
     (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (@Tropic.Op.subRow q9 q4 _)))
   have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28) _ q35
   have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q20 rfl) 2
   have q38 := Tropic.Lin.ofZero _ _ false q4 _ q36
   have q45 := fun (q43 : Tropic.Good q9 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q43)
   have q68 := Tropic.spot_intro q9 q17 20 (Tropic.Op.sub q9 q4 (q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))) + (1 - q3))) 49 rfl rfl
   have q69 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q4 (q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))) + (1 - q3)))) (@Tropic.Op.eqSub q9 q4 _) e
   have q70 := Tropic.Lin.ofGood q9 q17 false q4 false (Tropic.Op.sub q9 q4 (q2 + (1 - Cut.dim (a ⊔ a')) + (Cut.dim (b ⊓ b') + (1 - Cut.dim (b ⊔ b'))) + (1 - q3))) (Tropic.Pack.spot (Nat.pow 49 20)) q68 q69
   have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 12 q3 49 rfl rfl) (Tropic.Op.subRow q9 q3 q12)
   have q82 := Tropic.spot_intro q9 q17 13 (1 - Cut.dim (a ⊔ a')) 49 rfl rfl
   have q83 := Tropic.Lin.radd _ _ _ _ q82 _ _ q18 _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (Tropic.Op.subRow q9 q12 (Cut.dim (a ⊔ a')))
   have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q2 _ (@Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) _ _ q82 _ _ (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) rfl))
   have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q17 _ q19 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q81 _ q84)
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ q21 _ _ q29 _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _
     (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 17 _ 49 rfl rfl) rfl))
   have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q86) _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 18 _ 49 rfl rfl) q3 _ (Tropic.spot_intro q9 q17 12 q3 49 rfl rfl) q12 _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Tropic.Op.subRow q9 q12 q3)) _ q34)
   have q88 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q87)
   have q89 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (@Cut.dim_nonneg G κ C E (a ⊓ a'))
   have q90 := @Iff.mp (Cut.dim (a ⊔ a') ≤ 1) (Tropic.Good q9 true true q14) (Tropic.Op.leSub q9 (Cut.dim (a ⊔ a')) q12) (@Cut.unit G κ C E (a ⊔ a'))
   have q91 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q90
   have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 8)) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) q91
   have q93 := Tropic.Lin.ofGood _ _ true q11 false _ _ q21 (@Cut.dim_nonneg G κ C E (b ⊓ b'))
   have q94 := @Iff.mp (Cut.dim (b ⊔ b') ≤ 1) (Tropic.Good q9 true true q16) (Tropic.Op.leSub q9 (Cut.dim (b ⊔ b')) q12) (@Cut.unit G κ C E (b ⊔ b'))
   have q95 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q94
   have q96 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 10)) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q95
   have q98 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)
   have q104 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (@Tropic.Op.subRow q9 q2 _)))
   have q105 := Tropic.Lin.ofGood _ _ false q13 false _ _ q20 rfl
   have q108 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q94
   have q109 := @Iff.mp (q3 ≤ 1) (Tropic.Good q9 true true q11) (Tropic.Op.leSub q9 q3 q12) h
   have q110 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q109
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q110
   have q114 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q90
   have q115 := Tropic.Lin.ofGood _ _ true q2 false _ _ q21 (@Cut.dim_nonneg G κ C E (b ⊓ b'))
   have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) q114 (Tropic.Pack.spot (Nat.pow 49 10)) q115
   have q117 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q2 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q87)) _ q116
   have q138 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (@Cut.dim_nonneg G κ C E (a ⊓ a'))
   have q139 := Tropic.Lin.ofGood _ _ true q14 false _ _ q21 (@Cut.dim_nonneg G κ C E (b ⊓ b'))
   have q140 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 8)) q138 (Tropic.Pack.spot (Nat.pow 49 10)) q139
   have q141 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q87)) _ q140
   have q142 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q94
   have q143 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q109
   have q144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q143
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (@Tropic.Op.subRow q9 q2 _)) _
     (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.rzNeg q9 q17 _ q19) _ q23)) _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.rzNeg q9 q17 _ q27) _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.rzNeg q9 q17 _ q81) _ (@Tropic.Lin.rzNeg q9 q17 _ q83)))
   have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 q2 _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) _ _ q82 _ _ (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.rzNeg q9 q17 _ q30) _
     (@Tropic.Lin.radd q9 q17 _ _ q21 _ _ q29 _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) rfl))
   have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 16 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 17 _ 49 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 18 _ 49 rfl rfl) q3 _ (Tropic.spot_intro q9 q17 12 q3 49 rfl rfl) q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Tropic.Op.subRow q9 q12 q3)))
   have q164 := Tropic.Lin.rzPlus _ _ _ q163 _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 18 _ 49 rfl rfl) _ _
     (@Tropic.spot_intro q9 q17 19 _ 49 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q17 _ _ q68 _ _ (@Tropic.spot_intro q9 q17 19 _ 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (@Tropic.Op.subRow q9 q4 _)))
   have q165 := Tropic.Lin.rzPlus _ _ _ q161 _ (Tropic.Lin.rzPlus _ _ _ q162 _ q164)
   have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Lin.ofGood _ _ false q15 true _ _ q20 rfl) 2
   have q167 := Tropic.Lin.ofZero _ _ false q15 _ q165
   have q194 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (@Cut.dim_nonneg G κ C E (a ⊓ a'))
   have q195 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q90
   have q196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 8)) q194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) q195
   have q197 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q16 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q87)) _ q196
   have q198 := Tropic.Lin.ofGood _ _ true q16 false _ _ q21 (@Cut.dim_nonneg G κ C E (b ⊓ b'))
   have q199 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q109
   have q200 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 10)) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q199
   have q233 := Tropic.Lin.ofGood _ _ false q15 true _ _ q68 q69
   have q300 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))))) 49 rfl rfl
   have q302 := fun (q1 : ¬((AlmostEq p q2 0 ∧ AlmostEq p (Cut.dim (a ⊔ a')) 1) ∧ (AlmostEq p (Cut.dim (b ⊓ b')) 0 ∧ AlmostEq p (Cut.dim (b ⊔ b')) 1) ∧ AlmostEq p q3 1 ↔ Much p q4 1)) => have q77 := (fun (q6 : (AlmostEq p q2 0 ∧ AlmostEq p
     (Cut.dim (a ⊔ a')) 1) ∧ (AlmostEq p (Cut.dim (b ⊓ b')) 0 ∧ AlmostEq p (Cut.dim (b ⊔ b')) 1) ∧ AlmostEq p q3 1) => have q42 := (fun (q40 : ¬Tropic.Cmp q9 p q12 q4) => q1 (@Tropic.Op.iffPos _ _ q6 (@Iff.mpr _ _ (@Iff.refl _) q40)) :);
     have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45 :); have q48 := (fun (q39 : Tropic.Cmp q9 q10 q4 q13) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.left _ _ q6))) (Tropic.Step.cmp_link _ _ _ _ q39 q46) _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q42) q45 (@Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _
     (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q39 q46 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
     have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q48 :); have q52 := (fun (q50 : Tropic.Cmp q9 q10 q4 q14) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.left _ _ q6))) (Tropic.Step.cmp_link _ _ _ _ q50 q46) _ (@Tropic.Mag.plus q9 q17 p _
     (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q42) q45 (@Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _
     (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q50 q46 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :);
     have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 3)) q49 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 4))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q37) _ q54 :); have q57 := (@Iff.mp _ (¬Tropic.Cmp q9 p q12 q15) (@Iff.refl _) (And.left (@And.left _ _ (@And.right _ _ q6))) :);
     have q59 := (fun (q56 : Tropic.Cmp q9 q10 q4 q15) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q57 (Tropic.Step.cmp_link _ _ _ _ q56 q46) _
     (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q42) q45 (@Tropic.Mag.rootMark q9 p)) _
     (@Tropic.Mag.weak q9 q17 p q10 q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q56 q46 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :);
     (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q59 :); have q62 := (@Iff.mp _ (¬Tropic.Cmp q9 p q12 q16) (@Iff.refl _) (And.right (@And.left _ _
     (@And.right _ _ q6))) :); have q64 := (fun (q61 : Tropic.Cmp q9 q10 q4 q16) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q62
     (Tropic.Step.cmp_link _ _ _ _ q61 q46) _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q42) q45
     (@Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q61 q46 (@Tropic.Mag.twoMark q9 p)))
     (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 49 5)) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q65 :); have q74 := (fun (q7 : ¬Tropic.Cmp q9 q10 q4 q11) => have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q7 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) q67 (Tropic.Pack.spot (Nat.pow 49 20)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q55 _
     (Tropic.Lin.plus _ _ _ _ _ q66 _ q71) :); (Tropic.Lin.finish q9 q17 false q4 false (Tropic.Pack.spot (Nat.pow 49 0)) (@Tropic.spot_intro q9 _ 0 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15))
     (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 2))) (Tropic.Pack.spot (Nat.pow 49 20))))) q72 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) q46 :) :); have q75 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q46 :);
     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q75 _ (@Tropic.Mag.plus q9 q17 p _
     (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q42) q45 (@Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _
     (@Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q11 _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) (Classical.byContradiction q74) q46 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
     have q78 := (fun (q5 : ¬¬Grow p 1 q4) => q1 (Tropic.Op.iffNeg _ (Much p q4 1) q77 q5) :); have q79 := (@Iff.mp _ (¬Tropic.Cmp q9 p q12 q4) (@Iff.refl _) (Classical.byContradiction q78) :); have q134 := (fun
     (q103 : Tropic.Cmp q9 p q12 q13) => have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q103 q45 (Tropic.Mag.rootMark q9 p) :); have q130 := (fun
     (q106 : Tropic.Cmp q9 q10 q13 q2) => have q122 := (fun (q119 : Tropic.Good q9 true true q2) => have q120 := (Tropic.Step.sign_zero q9 q2 (@Cut.dim_nonneg G κ C E (a ⊓ a')) q119 :); (Tropic.Step.cmp_link _ _ _ _ q106
     (Tropic.Step.cmp_link _ _ _ _ q103 q45) q120 :) :); have q124 := (fun (q107 : ¬Tropic.Promo q9 true q2 q4) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q107 :);
     have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) q112 (Tropic.Pack.spot (Nat.pow 49 20)) (@Tropic.Lin.ofGood q9 q17 _ q2 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)) :);
     have q118 := (Tropic.Lin.plus _ _ _ _ _ q117 _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q113) :); (Tropic.Lin.finish q9 q17 true q2 true (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
     (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot (Nat.pow 49 20))))) q118 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) q122 :) :);
     have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q126 := (Tropic.Step.cmp_link _ _ _ _ q106 (Tropic.Step.cmp_link _ _ _ _ q103 q45) :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _
     (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p q10 q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q2 _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) q106 (Tropic.Step.cmp_link _ _ _ _ q103 q45) (@Tropic.Mag.twoMark q9 p)) _
     (@Tropic.Mag.weak q9 q17 p q10 q2 _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q125 q126 (@Tropic.Mag.twoMark q9 p))) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 (Tropic.Step.cmp_link _ q10 _ _ q125 q126) _ q128 (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :);
     have q131 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 8 q2 49 rfl rfl) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 7)) q105 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 8))) q131 :); (Tropic.Lin.finish q9 q17 false q13 true (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q104 _ q132) 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q103 q45) :) :); have q135 := (@Iff.mpr _ (¬Tropic.Cmp q9 p q12 q13) (Iff.refl (¬Grow p 1 q13)) q134 :); have q156 := (fun
     (q136 : Tropic.Cmp q9 p q12 q14) => have q150 := (fun (q148 : Tropic.Good q9 true false q14) => Tropic.Step.cmp_link _ _ _ _ q136 q45 (Tropic.Step.sign_zero _ _ q148 q90) :); have q152 := (fun (q137 : ¬Tropic.Promo q9 true q14 q4) =>
     have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q137 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) q145 (Tropic.Pack.spot (Nat.pow 49 20))
     (@Tropic.Lin.ofGood q9 q17 _ q14 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)) :); have q147 := (Tropic.Lin.plus _ _ _ _ _ q141 _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q146) :); (Tropic.Lin.finish q9 q17 true q14 false (Tropic.Pack.spot
     (Nat.pow 49 4)) (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4))
     (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8))
     (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot
     (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot (Nat.pow 49 20))))) q147 0
     (@Tropic.checked q9 q17 _ 49 rfl rfl) q150 :) :); have q153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152) :); have q154 := (Tropic.Step.cmp_link _ q10 _ _ q153 (Tropic.Step.cmp_link _ _ _ _ q136 q45) :);
     have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 q154 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q136 q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q4 _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q153 (Tropic.Step.cmp_link _ _ _ _ q136 q45) (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (@Iff.mpr _
     (¬Tropic.Cmp q9 p q12 q14) (Iff.refl (¬Grow p 1 q14)) q156 :); have q158 := (@And.intro (AlmostEq p q2 0) (AlmostEq p (Cut.dim (a ⊔ a')) 1) q135 q157 :); have q240 := (fun (q159 : Tropic.Cmp q9 p q12 q15) => have q171 := (fun
     (q168 : Tropic.Cmp q9 q10 q15 q13) => have q169 := (Tropic.Step.cmp_link _ _ _ _ q168 (Tropic.Step.cmp_link _ _ _ _ q159 q45) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q134 q169 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q159 q45
     (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q168 (Tropic.Step.cmp_link _ _ _ _ q159 q45) (@Tropic.Mag.twoMark q9 p)))
     (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q171 :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q159 q45 (Tropic.Mag.rootMark q9 p) :); have q188 := (fun (q173 : Tropic.Cmp q9 q10 q15 q14) => have q180 := (fun
     (q178 : Tropic.Good q9 true false q14) => Tropic.Step.cmp_link _ _ _ _ q173 (Tropic.Step.cmp_link _ _ _ _ q159 q45) (Tropic.Step.sign_zero _ _ q178 q90) :); have q182 := (fun (q174 : ¬Tropic.Promo q9 true q14 q4) =>
     have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) q175 (Tropic.Pack.spot (Nat.pow 49 20))
     (@Tropic.Lin.ofGood q9 q17 _ q14 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)) :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q141 _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q176) :); (Tropic.Lin.finish q9 q17 true q14 false (Tropic.Pack.spot
     (Nat.pow 49 4)) (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4))
     (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8))
     (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot
     (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot (Nat.pow 49 20))))) q177 0
     (@Tropic.checked q9 q17 _ 49 rfl rfl) q180 :) :); have q183 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182) :); have q184 := (Tropic.Step.cmp_link _ _ _ _ q173 (Tropic.Step.cmp_link _ _ _ _ q159 q45) :);
     have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p q10 q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q183 q184
     (@Tropic.Mag.twoMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q173 (Tropic.Step.cmp_link _ _ _ _ q159 q45)
     (@Tropic.Mag.twoMark q9 p))) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 (Tropic.Step.cmp_link _ q10 _ _ q183 q184) _ q186
     (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q187 :) :); have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q188 :); have q190 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) q172 (Tropic.Pack.spot (Nat.pow 49 4)) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q167 _ q166) _ q190 :); have q213 := (fun
     (q192 : Tropic.Cmp q9 q10 q15 q16) => have q206 := (fun (q204 : Tropic.Good q9 true false q16) => Tropic.Step.cmp_link _ _ _ _ q192 (Tropic.Step.cmp_link _ _ _ _ q159 q45) (Tropic.Step.sign_zero _ _ q204 q94) :); have q208 := (fun
     (q193 : ¬Tropic.Promo q9 true q16 q4) => have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q193 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 0))) q201 (Tropic.Pack.spot (Nat.pow 49 20)) (@Tropic.Lin.ofGood q9 q17 _ q16 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)) :); have q203 := (Tropic.Lin.plus _ _ _ _ _ q197 _ (Tropic.Lin.plus _ _ _ _ _ q200 _ q202) :);
     (Tropic.Lin.finish q9 q17 true q16 false (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
     (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10))
     (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot
     (Nat.pow 49 20))))) q203 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) q206 :) :); have q209 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q208) :); have q210 := (Tropic.Step.cmp_link _ _ _ _ q192
     (Tropic.Step.cmp_link _ _ _ _ q159 q45) :); have q211 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p q10 q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q16 _
     (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q192 (Tropic.Step.cmp_link _ _ _ _ q159 q45) (@Tropic.Mag.twoMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q16 _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q4 _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q209 q210 (@Tropic.Mag.twoMark q9 p))) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79
     (Tropic.Step.cmp_link _ q10 _ _ q209 q210) _ q211 (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q214 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q213 :);
     have q229 := (fun (q215 : Tropic.Cmp q9 q10 q15 q11) => have q222 := (fun (q220 : Tropic.Good q9 true false q11) => Tropic.Step.cmp_link _ _ _ _ q215 (Tropic.Step.cmp_link _ _ _ _ q159 q45) (Tropic.Step.sign_zero _ _ q220 q109) :);
     have q224 := (fun (q216 : ¬Tropic.Promo q9 true q11 q4) => have q217 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 0))) q217 (Tropic.Pack.spot (Nat.pow 49 20)) q98 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q218) :); (Tropic.Lin.finish q9 q17 true q11 false
     (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot
     (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot (Nat.pow 49 20))))) q219 0
     (@Tropic.checked q9 q17 _ 49 rfl rfl) q222 :) :); have q225 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :); have q226 := (Tropic.Step.cmp_link _ _ _ _ q215 (Tropic.Step.cmp_link _ _ _ _ q159 q45) :);
     have q227 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p q10 q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q11 _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q215
     (Tropic.Step.cmp_link _ _ _ _ q159 q45) (@Tropic.Mag.twoMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q11 _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q225 q226
     (@Tropic.Mag.twoMark q9 p))) :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 (Tropic.Step.cmp_link _ q10 _ _ q225 q226) _ q227
     (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q228 :) :); have q230 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q229 :); have q231 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 49 6)) q214 (Tropic.Pack.spot (Nat.pow 49 2)) q230 :); have q237 := (fun (q160 : ¬Tropic.Cmp q9 q10 q15 q4) => have q232 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q160 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 0)) q232 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))) q233 :);
     have q235 := (Tropic.Lin.plus _ _ _ _ _ q191 _ (Tropic.Lin.plus _ _ _ _ _ q231 _ q234) :); (Tropic.Lin.finish q9 q17 false q15 false (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot
     (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 1)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14))
     (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))) 2))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.spot (Nat.pow 49 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 2))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))))) q235 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q159 q45) :) :); have q238 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q237) (Tropic.Step.cmp_link _ _ _ _ q159 q45) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 q238 _
     (@Tropic.Mag.plus q9 q17 p _ q185 _ (@Tropic.Mag.weak q9 q17 p q10 q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q237)
     (Tropic.Step.cmp_link _ _ _ _ q159 q45) (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q239 :) :); have q241 := (@Iff.mpr _ (¬Tropic.Cmp q9 p q12 q15) (Iff.refl (¬Grow p 1 q15)) q240 :);
     have q255 := (fun (q242 : Tropic.Cmp q9 p q12 q16) => have q249 := (fun (q247 : Tropic.Good q9 true false q16) => Tropic.Step.cmp_link _ _ _ _ q242 q45 (Tropic.Step.sign_zero _ _ q247 q94) :); have q251 := (fun
     (q243 : ¬Tropic.Promo q9 true q16 q4) => have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 0))) q244 (Tropic.Pack.spot (Nat.pow 49 20)) (@Tropic.Lin.ofGood q9 q17 _ q16 _ _ _ q68 (Tropic.Step.of_zero _ _ false q69)) :); have q246 := (Tropic.Lin.plus _ _ _ _ _ q197 _ (Tropic.Lin.plus _ _ _ _ _ q200 _ q245) :);
     (Tropic.Lin.finish q9 q17 true q16 false (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
     (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10))
     (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot
     (Nat.pow 49 20))))) q246 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) q249 :) :); have q252 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q251) :); have q253 := (Tropic.Step.cmp_link _ q10 _ _ q252
     (Tropic.Step.cmp_link _ _ _ _ q242 q45) :); have q254 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 q253 _ (@Tropic.Mag.plus q9 q17 p _
     (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q242 q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q16 _
     (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q252 (Tropic.Step.cmp_link _ _ _ _ q242 q45) (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :);
     (Tropic.Mag.finish _ _ q254 :) :); have q256 := (@Iff.mpr _ (¬Tropic.Cmp q9 p q12 q16) (Iff.refl (¬Grow p 1 q16)) q255 :); have q257 := (@And.intro (AlmostEq p (Cut.dim (b ⊓ b')) 0) (AlmostEq p (Cut.dim (b ⊔ b')) 1) q241 q256 :);
     have q291 := (fun (q102 : ¬Tropic.Cmp q9 p q12 q11) => have q258 := (@And.intro _ (AlmostEq p q3 1) q257 (@Iff.mpr _ _ (@Iff.refl _) q102) :); have q259 := (@Iff.mp _ (¬Tropic.Cmp q9 p q12 q11) (@Iff.refl _) (And.right (And.right
     (And.intro q158 q258))) :); have q264 := (fun (q262 : ¬Tropic.Cmp q9 p q12 q4) => q1 (@Tropic.Op.iffPos _ _ (And.intro q158 q258) (@Iff.mpr _ _ (@Iff.refl _) q262)) :); have q265 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q264) q45 :); have q267 := (fun (q261 : Tropic.Cmp q9 q10 q4 q13) => have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl)
     (@Iff.mp _ _ (Iff.refl (¬Grow p 1 q13)) (@And.left _ _ (@And.left _ _ (And.intro q158 q258)))) (Tropic.Step.cmp_link _ _ _ _ q261 q265) _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q264) q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q13 _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q261 q265 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :);
     have q268 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 3 q13 49 rfl rfl) q267 :); have q271 := (fun (q269 : Tropic.Cmp q9 q10 q4 q14) => have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Iff.mp _ _ (Iff.refl (¬Grow p 1 q14)) (@And.right _ _ (@And.left _ _ (And.intro q158 q258)))) (Tropic.Step.cmp_link _ _ _ _ q269 q265) _
     (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q264) q45 (Tropic.Mag.rootMark q9 p)) _
     (@Tropic.Mag.weak q9 q17 p q10 q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q269 q265 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :);
     (Tropic.Mag.finish _ _ q270 :) :); have q272 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 4 q14 49 rfl rfl) q271 :); have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 3)) q268
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) q272 :); have q274 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q37) _ q273 :); have q277 := (fun (q275 : Tropic.Cmp q9 q10 q4 q15) =>
     have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Iff.mp _ _ (Iff.refl (¬Grow p 1 q15)) (@And.left _ _ (@And.left _ _ (And.right
     (And.intro q158 q258))))) (Tropic.Step.cmp_link _ _ _ _ q275 q265) _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl)
     (Classical.byContradiction q264) q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q275 q265 (@Tropic.Mag.twoMark q9 p)))
     (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q276 :) :); have q278 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 5 q15 49 rfl rfl) q277 :); have q281 := (fun
     (q279 : Tropic.Cmp q9 q10 q4 q16) => have q280 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) (@Iff.mp _ _ (Iff.refl (¬Grow p 1 q16)) (@And.right _ _
     (@And.left _ _ (And.right (And.intro q158 q258))))) (Tropic.Step.cmp_link _ _ _ _ q279 q265) _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Classical.byContradiction q264) q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q16 _
     (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q279 q265 (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q280 :) :); have q282 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q17 6 q16 49 rfl rfl) q281 :); have q283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 5)) q278 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q282 :); have q288 := (fun
     (q260 : ¬Tropic.Cmp q9 q10 q4 q11) => have q284 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) q260 :); have q285 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 2))) q284 (Tropic.Pack.spot (Nat.pow 49 20)) q70 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ q274 _ (Tropic.Lin.plus _ _ _ _ _ q283 _ q285) :); (Tropic.Lin.finish q9 q17 false q4 false (Tropic.Pack.spot (Nat.pow 49 0))
     (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
     (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 0))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))) (Tropic.Pack.spot (Nat.pow 49 20))))) q286 0
     (@Tropic.checked q9 q17 _ 49 rfl rfl) q265 :) :); have q289 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q288) q265 :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q259 q289 _ (@Tropic.Mag.plus q9 q17 p _ (@Tropic.Mag.weak q9 q17 p p q12 _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl)
     (Classical.byContradiction q264) q45 (Tropic.Mag.rootMark q9 p)) _ (@Tropic.Mag.weak q9 q17 p q10 q4 _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q11 _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) (Classical.byContradiction q288) q265
     (@Tropic.Mag.twoMark q9 p))) (@Tropic.checked q9 q17 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q290 :) :); have q293 := (fun (q101 : Tropic.Good q9 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q291) q45
     (Tropic.Step.sign_zero _ _ q101 q109) :); have q295 := (fun (q80 : ¬Tropic.Promo q9 true q11 q4) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q80 :); have q99 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) q97 (Tropic.Pack.spot (Nat.pow 49 20)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) :);
     (Tropic.Lin.finish q9 q17 true q11 false (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
     (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10))
     (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot
     (Nat.pow 49 20))))) q100 0 (@Tropic.checked q9 q17 _ 49 rfl rfl) q293 :) :); have q296 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q295) :); have q297 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q291) q45 :); have q298 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) (Classical.byContradiction q291) q45
     (Tropic.Mag.rootMark q9 p) :); have q299 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q17 2 q11 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) q296 q297 (Tropic.Mag.twoMark q9 p) :);
     have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q4 49 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q12 49 rfl rfl) q79 (Tropic.Step.cmp_link _ q10 _ _ q296 q297) _ (Tropic.Mag.plus _ _ _ _ q298 _ q299) q300 :);
     (Tropic.Mag.finish _ _ q301 :)
   exact Classical.byContradiction q302)

theorem bad_bounds {V : C.Obj} (a a' b b' c : V.Sub) :
    0 ≤ bad a a' b b' c ∧ bad a a' b b' c ≤ 5 * V.dim := by
  have bd (u : V.Sub) : 0 ≤ u.dim ∧ u.dim ≤ V.dim :=
    ⟨u.dim_nonneg,by simpa using Sub.dim_mono (le_top (a := u))⟩
  unfold bad apart
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Sub.dim (a ⊓ a') + (dim V - Sub.dim (a ⊔ a')) + (Sub.dim (b ⊓ b') + (dim V - Sub.dim (b ⊔ b'))) + (dim V - Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Op.sub q5 q2 (5 * dim V)
   let q7 : (Tropic.Basis q5) := { base := 43, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => dim V - Sub.dim (a ⊔ a')) fun h => Sub.dim (a ⊔ a')) (Tropic.fork q5 2 (fun h => dim V) (Tropic.fork q5 3
                                     (fun h => Sub.dim (a ⊓ a')) fun h => Sub.dim (a ⊓ a') + (dim V - Sub.dim (a ⊔ a'))))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => dim V - Sub.dim (b ⊔ b')) fun h => Sub.dim (b ⊔ b')) (Tropic.fork q5 7
                                     (fun h => Sub.dim (b ⊓ b')) (Tropic.fork q5 8 (fun h => Sub.dim (b ⊓ b') + (dim V - Sub.dim (b ⊔ b'))) fun h => Sub.dim (a ⊓ a') + (dim V - Sub.dim (a ⊔ a')) + (Sub.dim (b ⊓ b') + (dim V - Sub.dim
                                     (b ⊔ b'))))))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => dim V - Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)) fun h => Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)) (Tropic.fork q5 12 (fun h => q2)
     (Tropic.fork q5 13 (fun h => 5 * dim V) fun h => q6))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Tropic.Op.sub q5 (Sub.dim (a ⊓ a')) (dim V)) fun h => Tropic.Op.sub q5 (Sub.dim (b ⊓ b')) (dim V)) (Tropic.fork q5 17 (fun h =>
     Tropic.Op.sub q5 (Sub.dim (a ⊔ a')) (dim V)) (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 (Sub.dim (b ⊔ b')) (dim V)) fun h => Tropic.Op.sub q5 (Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)) (dim V))))) }
   have q8 := Tropic.spot_intro q5 q7 0 (dim V - Sub.dim (a ⊔ a')) 43 rfl rfl
   have q9 := Tropic.spot_intro q5 q7 1 (Sub.dim (a ⊔ a')) 43 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) (Tropic.Op.subRow q5 (dim V) (Sub.dim (a ⊔ a')))
   have q11 := Tropic.spot_intro q5 q7 3 (Sub.dim (a ⊓ a')) 43 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ q8 _ _ (@Tropic.spot_intro q5 q7 4 _ 43 rfl rfl) rfl
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q12
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 5 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 6 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 7 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 5 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 8 _ 43 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 4 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 9 _ 43 rfl rfl) rfl))
   have q15 := Tropic.spot_intro q5 q7 13 (5 * dim V) 43 rfl rfl
   have q16 := Tropic.Op.scaleMul q5 5 (dim V) (5 * dim V) 1 5 rfl (Tropic.Op.castRow q5 5)
   have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 9 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 10 _ 43 rfl rfl) q2 _ (@Tropic.spot_intro q5 q7 12 q2 43 rfl rfl) rfl) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 10 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 11 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q7 _ (@Tropic.Lin.radd q5 q7 q6 _ (@Tropic.spot_intro q5 q7 14 q6 43 rfl rfl) _ _ q15 q2 _ (@Tropic.spot_intro q5 q7 12 q2 43 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _
     (@Tropic.Lin.rzPlus q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 15 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ q11 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q7 _ _
     (@Tropic.spot_intro q5 q7 16 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 7 _ 43 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q22 := Tropic.Lin.ofGood _ _ true q6 false _ _ q9 (And.left (bd (a ⊔ a')))
   have q23 := Tropic.spot_intro q5 q7 6 (Sub.dim (b ⊔ b')) 43 rfl rfl
   have q24 := Tropic.Lin.ofGood _ _ true q6 false _ _ q23 (And.left (bd (b ⊔ b')))
   have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 1)) q22 (Tropic.Pack.spot (Nat.pow 43 6)) q24
   have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q25
   have q27 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q7 11 _ 43 rfl rfl) (And.left (bd (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)))
   have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Sub.dim (a ⊓ a')) (dim V))) (Tropic.Op.leSub q5 (Sub.dim (a ⊓ a')) (dim V)) (And.right (bd (a ⊓ a')))
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q7 15 _ 43 rfl rfl) q28
   have q30 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Sub.dim (b ⊓ b')) (dim V))) (Tropic.Op.leSub q5 (Sub.dim (b ⊓ b')) (dim V)) (And.right (bd (b ⊓ b')))
   have q31 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q7 16 _ 43 rfl rfl) q30
   have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q31
   have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 11)) q27 _ q32
   have q36 := Tropic.spot_intro q5 q7 5 (dim V - Sub.dim (b ⊔ b')) 43 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ q23 _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) (Tropic.Op.subRow q5 (dim V) (Sub.dim (b ⊔ b')))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 7 _ 43 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q5 q7 8 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q7 _
     (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 4 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 9 _ 43 rfl rfl) rfl))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q7 _ q10 _ (@Tropic.Lin.rzNeg q5 q7 _ q12)) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 10 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 11 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q7 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 9 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 10 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q5 q7 12 q2 43 rfl rfl) rfl))
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 17 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ q9 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzPlus q5 q7 _
     (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ q23 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 19 _ 43 rfl rfl) _ _
     (Tropic.spot_intro q5 q7 2 (dim V) 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q7 11 _ 43 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
   have q43 := Tropic.Lin.ofGood _ _ true q2 false _ _ q11 (And.left (bd (a ⊓ a')))
   have q44 := Tropic.spot_intro q5 q7 7 (Sub.dim (b ⊓ b')) 43 rfl rfl
   have q45 := Tropic.Lin.ofGood _ _ true q2 false _ _ q44 (And.left (bd (b ⊓ b')))
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q43 (Tropic.Pack.spot (Nat.pow 43 7)) q45
   have q47 := Tropic.Lin.ofZero _ _ true q2 _ q42
   have q48 := Tropic.spot_intro q5 q7 18 (Tropic.Op.sub q5 (Sub.dim (b ⊔ b')) (dim V)) 43 rfl rfl
   have q49 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Sub.dim (b ⊔ b')) (dim V))) (Tropic.Op.leSub q5 (Sub.dim (b ⊔ b')) (dim V)) (And.right (bd (b ⊔ b')))
   have q50 := Tropic.spot_intro q5 q7 19 (Tropic.Op.sub q5 (Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)) (dim V)) 43 rfl rfl
   have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Sub.dim (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)) (dim V))) (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (bd (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)))
   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q50 q51)
   have q53 := Tropic.spot_intro q5 q7 17 (Tropic.Op.sub q5 (Sub.dim (a ⊔ a')) (dim V)) 43 rfl rfl
   have q54 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Sub.dim (a ⊔ a')) (dim V))) (Tropic.Op.leSub q5 (Sub.dim (a ⊔ a')) (dim V)) (And.right (bd (a ⊔ a')))
   have q55 := Tropic.Lin.ofGood q5 q7 true q2 true (Tropic.Op.sub q5 (Sub.dim (a ⊔ a')) (dim V)) (Tropic.Pack.spot (Nat.pow 43 17)) q53 q54
   have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) q55 _ q52
   have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q46) _ q56
   have q59 := fun (q35 : ¬Tropic.Good q5 true false q2) => Tropic.Lin.finish q5 q7 true q2 false (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro q5 q7 12 q2 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
     (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
     (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 19)))))) q57 0 (@Tropic.checked q5 q7 _ 43 rfl rfl) q35
   have q63 := fun (q1 : ¬(0 ≤ q2 ∧ q2 ≤ 5 * dim V)) => have q61 := (fun (q34 : Tropic.Good q5 true true q6) => have q60 := (@And.intro (0 ≤ q2) _ (Classical.byContradiction q59) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) q34) :);
     (q1 q60 :) :); (Tropic.Lin.finish q5 q7 true q6 true (Tropic.Pack.spot (Nat.pow 43 14)) (@Tropic.spot_intro _ _ 14 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
                       (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 43 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15))
                       (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 43 7)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q33) 0 (@Tropic.checked q5 q7 _ 43 rfl rfl) q61 :)
   exact Classical.byContradiction q63)

end OAI.NumberTheory.RankCircuits.XTR.Lab
