-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Curve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Curve.Cover

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

variable {a : Cover z.yard X X'} {b : Cover z.yard Y Y'}

abbrev base (a : Cover z.yard X X') : Back z X a.hot := a.root

/-- Straight lattice. -/
def Straight (a : Cover z.yard X X') : Prop :=
  ∀ ⦃p⦄, z.Has p → (a.way p).lattice = (a.hot p).rollIm (z.B / 2)

namespace Straight

variable (h : a.Straight)
include h

theorem prod (k : b.Straight) : (a.prod b).Straight := by
  intro p hp
  change ((a.way p).prod (b.way p)).lattice = (a.hot p ×ₕ b.hot p).rollIm _
  rw [Portal.lattice_prod,h hp,k hp,Portal.rollIm_prod]

theorem gainAt (hp : z.Has p) (U : X.Sub) : a.gainAt U p = 0 := by
  have hu := a.free_red_doubled hp U
  rw [Cover.gainAt,Portal.cross,h hp,hu.inf_rollIm (a.free_doubled hp),hu.dim_roll]
  have e : max (2*z.B - max (z.B / 2) 0) 0 = 3*z.B / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := z.toParams
                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q4 := Params.B q2
                                                              let q5 := q4 / 2
                                                              let q6 := max q5 0
                                                              let q7 := 2 * q4 - q6
                                                              let q8 := max q7 0
                                                              have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                              let q10 := 3 * q4 / 2
                                                              have q12 := @Scale.instIsStrictOrderedRingR q2.G
                                                              let q13 : (Cash.Proof.Setup (Scale.R q2.G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q12 }
                                                              let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL (Scale.R q2.G) q13 q14) (@Eq.refl Bool true)
                                                              have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R q2.G) q13 3) (@Cash.Proof.normAtom (Scale.R q2.G) q13 q4) q15
                                                              have q17 := @Cash.Proof.epsL (Scale.R q2.G) q13 Cash.Proof.eps
                                                              have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                                                              have q19 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Scale.R q2.G) q13 2) q18
                                                              have q20 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR _ _ q14) rfl
                                                              have q21 := Eq.trans (@Cash.Rules.div_rule _ _ _ _) (@Cash.Proof.normMul _ q13 _ _ _ _ _ q16 q19 q20)
                                                              let q22 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                              have q23 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q8) q23
                                                              let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                              have q26 := @Cash.Proof.aj (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨3, 0, 1⟩ q14) q25
                                                              have q28 := fun (q11 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q10) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q24 q26) q11
                                                              have q30 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 q14 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                              have q31 := @Cash.Proof.ajs (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 3, 1⟩ q14)
                                                              have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q8) (Cash.Proof.normNeg _ _ _ q21 q30) q31
                                                              have q33 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt q10 q8) => Cash.Proof.certify _ _ _ _ q32 q29
                                                              let q37 := max q5 0
                                                              have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR _ _ q14) rfl
                                                              have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q4) q19 q38
                                                              have q40 := Eq.trans (@Cash.Rules.div_rule (Scale.R q2.G) q13 q4 2) q39
                                                              have q41 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q6) q41
                                                              let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                              have q44 := @Cash.Proof.ajs (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) q43
                                                              have q46 := fun (q36 : q37 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q40 q42 q44) q36
                                                              have q49 := fun (q47 : q37 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q6 _ q43 q43 (@Cash.Proof.normZero _ _) q42
                                                                (@Cash.Proof.azl _ _ q43)) q47
                                                              have q50 := And.right (@Cash.Rules.max_rule (Scale.R q2.G) q13 q5 0)
                                                              have q52 := And.left (@Cash.Rules.max_rule (Scale.R q2.G) q13 q5 0)
                                                              have q53 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                              have q54 := @Cash.Proof.aj (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q14)
                                                              have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q6) (Cash.Proof.normNeg _ _ _ q40 q53) q54
                                                              have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q52
                                                              have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R q2.G) q13 q14) rfl
                                                              have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R q2.G) q13 2) (@Cash.Proof.normAtom (Scale.R q2.G) q13 q4) q57
                                                              have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R q2.G) q13) (@Cash.Proof.azl (Scale.R q2.G) q13 Cash.Proof.z)
                                                              have q60 := @Cash.Proof.azr (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14)
                                                              have q61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q59 q60) (Back.B2_pos z)
                                                              have q62 := @Cash.Proof.hpos (Scale.R q2.G) q13 (⟨1, 0, 3⟩) rfl
                                                              have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR _ _ q14) rfl
                                                              have q64 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 (Cash.Proof.hmul _ _ _ _ _ q61 q62 q63) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q14 _ _
                                                                (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _))
                                                              have q66 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq q43) => have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q64 (@Cash.Proof.cLeaf _ _ _ _ _
                                                                (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q65 :)
                                                              have q67 := Or.resolve_right (Or.imp q46 q49 (And.right q50)) q66
                                                              have q68 := Cash.Proof.normSub _ _ _ _ _ q58 q42 (@Cash.Proof.ajs _ _ _ q43)
                                                              have q69 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q70 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl (Scale.R q2.G) q13 Cash.Proof.z)
                                                              have q72 := @Cash.Proof.ajs (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                ⟨0, 2, 0⟩ q14))
                                                              have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R q2.G) q13 q8) (Cash.Proof.normNeg _ _ _ q68 q71) q72
                                                              have q74 := And.left (@Cash.Rules.max_rule (Scale.R q2.G) q13 q7 0)
                                                              have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q74
                                                              have q76 := @Cash.Proof.aLeaf (Scale.R q2.G) q13 q14 (⟨3, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) rfl
                                                              have q77 := @Cash.Proof.cLeaf (Scale.R q2.G) q13 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q78 := @Cash.Proof.azr (Scale.R q2.G) q13 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q14))
                                                              have q79 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q76 q54) q77 q78
                                                              have q81 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ q14) q25)) => have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67
                                                                (Cash.Proof.hadd _ _ _ _ _ q35 q75 q79) (@Cash.Proof.both _ _ q43 _ _ _ _ _ _ q69 q53 (@Cash.Proof.azl (Scale.R q2.G) q13 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
                                                              let q84 := max q7 0
                                                              have q86 := fun (q83 : q84 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q7 q8 _ q25 _ q68 q24 (@Cash.Proof.aj _ _ _ q25)) q83
                                                              have q89 := fun (q87 : q84 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q8 _ q25 q25 (@Cash.Proof.normZero (Scale.R q2.G) q13) q24
                                                                (@Cash.Proof.azl _ _ q25)) q87
                                                              have q90 := And.right (@Cash.Rules.max_rule (Scale.R q2.G) q13 q7 0)
                                                              have q92 := @Cash.Proof.aLeaf (Scale.R q2.G) q13 q14 (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) (⟨0, 2, 0⟩) rfl
                                                              have q93 := @Cash.Proof.aj (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q14)
                                                              have q94 := @Cash.Proof.aj (Scale.R q2.G) q13 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q14)) (Cash.Proof.leaf
                                                                ⟨1, 0, 0⟩ q22)
                                                              have q95 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q92 q93) q94
                                                              have q99 := @Cash.Proof.hpos (Scale.R q2.G) q13 (⟨3, 0, 3⟩) rfl
                                                              have q100 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 3⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR _ _ q14) rfl
                                                              have q101 := @Cash.Proof.azl (Scale.R q2.G) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                                                              have q104 := fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22))) => have q97 := (fun
                                                                (q91 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q43 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14)) q25)) =>
                                                                have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q91 (Cash.Proof.hadd _ _ _ _ _ q56 q82 q95) (@Cash.Proof.both _ _ _ q25 _ _ _ _ _ q71 q77 (@Cash.Proof.azl
                                                                (Scale.R q2.G) q13 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :) :); have q98 := (Or.resolve_left (Or.imp q86 q89 (And.right q90)) q97 :);
                                                                have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q61 q99 q100) q82 (Cash.Proof.right0 _ _ _ _ _ q30 q101) :);
                                                                have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q102 q77 :); (Cash.Proof.hfalse q103 :)
                                                              have q105 := fun (q1 : ¬q8 = q10) => have q34 := (Or.imp q28 q33 (@Cash.Proof.neCases _ _ q8 q10 q1) :); (Or.elim q34 q81 q104 :)
                                                              exact Classical.byContradiction q105)
  change max (2*z.B - max (z.B / 2) 0) 0 * _ - 3*z.B / 2 * _ = 0
  rw [e,sub_self]

theorem gain (U : X.Sub) : a.gain U = 0 := by
  unfold Cover.gain
  rw [Scale.sumOn_congr _ (a.legal_gains U)
    (g:=fun _ => 0) (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (fun p hp => h.gainAt hp U)]
  simp

theorem mark (U : X.Sub) :
    a.label.mark U = z.height (a.base.cold.pull ⊥) - z.height (a.base.cold.pull U) := by
  rw [a.mark_label,h.gain,add_zero]
  rfl

theorem mark_top :
    a.label.mark ⊤ = z.height (a.base.cold.pull ⊥) := by
  rw [h.mark,a.base.flat,sub_zero]

theorem clip_le (U : X.Sub) (q : z.roof.Speed) :
    a.label.clip U q ≤ z.height (a.base.cold.pull ⊥) := by
  obtain ⟨V,hv⟩ := a.label.best U q
  rw [hv.clip,h.mark]
  exact (sub_le_self _ (mul_nonneg q.nonneg (U.delta_nonneg V))).trans
    (sub_le_self _ (z.Q.ht_nonneg ..))

theorem clip_top (q : z.roof.Speed) :
    a.label.clip ⊤ q = z.height (a.base.cold.pull ⊥) :=
  le_antisymm (h.clip_le _ q) (h.mark_top ▸ a.label.mark_le_clip _ q)

theorem vol_le (q : z.roof.Speed) : a.label.vol q ≤ z.height (a.base.cold.pull ⊥) :=
  (sub_le_self _ (a.label.clip_bot_nonneg q)).trans (h.clip_le ⊤ q)

theorem le_vol (U : X.Sub) (q : z.roof.Speed) : a.label.d U q ≤ a.label.vol q := by
  rw [vol,d,d,h.clip_top]
  gcongr
  exact h.clip_le U q

theorem vol_nonneg (q : z.roof.Speed) : 0 ≤ a.label.vol q := by simpa using h.le_vol ⊥ q

theorem loss (U : X.Sub) (q : z.roof.Speed) :
    a.label.vol q - a.label.d U q ≤ z.height (a.base.cold.pull U) := by
  rw [vol,d,d,h.clip_top,sub_sub_sub_cancel_right]
  have e := a.label.mark_le_clip U q
  rw [h.mark] at e
  exact sub_le_comm.mp e

theorem pole_le (k : b.Straight) (f : X ⟶ₕ Y) (q : z.roof.Speed) :
    a.label.pole b.label f q + b.label.vol q ≤ₐ[z.h.v]
      z.height ((a.prod b).base.cold.pull f.graph) := by
  have w := a.label.vol_prod b.label q
  rw [a.prod_label] at w
  rw [pole,a.prod_label]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := z.toChassis
   let qq3 := Scale.v qq2.h
   have qq4 := Chassis.C._proof_2 qq2
   let qq5 := d (label (Cover.prod a b)) f.graph q
   let qq6 := Scale.R.val (vol (label a) q - qq5) + Scale.R.val (vol (label b) q)
   let qq7 := Scale.R.val (Chassis.height qq2 (Stage.pull (base (Cover.prod a b)).cold f.graph))
   have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq9 }
   let qq11 := qq6 - qq7
   let qq12 := max qq11 0
   let qq13 := Tropic.Op.sub qq10 qq12 (Tropic.Step.zero qq10)
   let qq14 := vol (label (Cover.prod a b)) q
   let qq15 : (Tropic.Basis qq10) := { base := 33, env := Tropic.fork qq10 7 (Tropic.fork qq10 3 (Tropic.fork qq10 1 (Tropic.fork qq10 0 (fun h => Scale.R.val qq14 - (Scale.R.val (vol (label a) q) + Scale.R.val (vol (label b) q))) fun h =>
                                         Tropic.Step.one qq10) (Tropic.fork qq10 2 (fun h => qq12) fun h => qq13)) (Tropic.fork qq10 5 (Tropic.fork qq10 4 (fun h => Scale.R.val (vol (label a) q) - Scale.R.val qq5) fun h => Scale.R.val qq5)
                                         (Tropic.fork qq10 6 (fun h => Scale.R.val (vol (label a) q)) fun h => Scale.R.val (vol (label b) q)))) (Tropic.fork qq10 11 (Tropic.fork qq10 9 (Tropic.fork qq10 8 (fun h => qq6) fun h => qq11)
     (Tropic.fork qq10 10 (fun h => qq7) fun h => Tropic.Op.sub qq10 qq12 qq11)) (Tropic.fork qq10 13 (Tropic.fork qq10 12 (fun h => Tropic.Step.zero qq10) fun h => Scale.R.val (vol (label a) q) + Scale.R.val (vol (label b) q))
     (Tropic.fork qq10 14 (fun h => Scale.R.val qq14) (Tropic.fork qq10 15 (fun h => Scale.R.val qq14 - Scale.R.val qq5) fun h => Tropic.Op.sub qq10 (Scale.R.val qq14 - Scale.R.val qq5) qq7)))) }
   have qq16 := Tropic.spot_intro qq10 qq15 4 (Scale.R.val (vol (label a) q) - Scale.R.val qq5) 33 rfl rfl
   have qq17 := Tropic.spot_intro qq10 qq15 5 (Scale.R.val qq5) 33 rfl rfl
   have qq18 := Tropic.spot_intro qq10 qq15 6 (Scale.R.val (vol (label a) q)) 33 rfl rfl
   have qq19 := Tropic.Op.subRow qq10 (Scale.R.val (vol (label a) q)) (Scale.R.val qq5)
   have qq20 := Tropic.Lin.radd _ _ _ _ qq16 _ _ qq17 _ _ qq18 qq19
   have qq21 := Tropic.spot_intro qq10 qq15 7 (Scale.R.val (vol (label b) q)) 33 rfl rfl
   have qq22 := Tropic.Lin.radd _ _ _ _ qq16 _ _ qq21 _ _ (Tropic.spot_intro qq10 qq15 8 qq6 33 rfl rfl) rfl
   have qq23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq20) _ qq22
   have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 qq11 _ (@Tropic.spot_intro qq10 qq15 9 qq11 33 rfl rfl) qq7 _ (@Tropic.spot_intro qq10 qq15 10 qq7 33 rfl rfl) qq6 _
     (Tropic.spot_intro qq10 qq15 8 qq6 33 rfl rfl) (@Tropic.Op.subRow qq10 qq6 qq7))) _ (@Tropic.Lin.radd qq10 qq15 _ _ (@Tropic.spot_intro qq10 qq15 11 _ 33 rfl rfl) qq11 _ (@Tropic.spot_intro qq10 qq15 9 qq11 33 rfl rfl) qq12 _
     (@Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl) (@Tropic.Op.subRow qq10 qq12 qq11))
   have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 qq13 _ (@Tropic.spot_intro qq10 qq15 3 qq13 33 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq15 12 _ 33 rfl rfl) qq12 _
     (@Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl) (@Tropic.Op.subRow qq10 qq12 _))) _ (@Tropic.Lin.rzNeg qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 _ _ qq18 _ _ qq21 _ _ (@Tropic.spot_intro qq10 qq15 13 _ 33 rfl rfl) rfl))
   have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 _ _ (@Tropic.spot_intro qq10 qq15 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq15 13 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro qq10 qq15 14 _ 33 rfl rfl) (@Tropic.Op.subRow qq10 _ _))) _ (@Tropic.Lin.rzPlus qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 _ _ (@Tropic.spot_intro qq10 qq15 15 _ 33 rfl rfl) _ _ qq17 _ _
     (@Tropic.spot_intro qq10 qq15 14 _ 33 rfl rfl) (@Tropic.Op.subRow qq10 _ _)) _ (@Tropic.Lin.radd qq10 qq15 _ _ (@Tropic.spot_intro qq10 qq15 16 _ 33 rfl rfl) qq7 _ (@Tropic.spot_intro qq10 qq15 10 qq7 33 rfl rfl) _ _
     (@Tropic.spot_intro qq10 qq15 15 _ 33 rfl rfl) (@Tropic.Op.subRow qq10 _ qq7)))
   have qq27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq24) _ (Tropic.Lin.rzPlus _ _ _ qq25 _ qq26)
   have qq28 := Tropic.spot_intro qq10 qq15 12 (Tropic.Step.zero qq10) 33 rfl rfl
   have qq29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq10))
   have qq30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq27) (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq28 qq29)
   let qq33 := Tropic.Step.two qq10
   have qq34 := Tropic.Lin.ofZero _ _ false qq12 _ (@Tropic.Lin.rzNeg qq10 qq15 _ (@Tropic.Lin.radd qq10 qq15 qq13 _ (@Tropic.spot_intro qq10 qq15 3 qq13 33 rfl rfl) _ _ qq28 qq12 _ (Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl)
     (@Tropic.Op.subRow qq10 qq12 _)))
   have qq35 := Tropic.Lin.ofGood _ _ false qq12 false _ _ qq28 rfl
   have qq48 := @Iff.mp (Scale.R.val (qq14 - qq5) ≤ qq7) (Tropic.Good qq10 true true (Tropic.Op.sub qq10 (Scale.R.val qq14 - Scale.R.val qq5) qq7)) (@Tropic.Op.leSub qq10 _ qq7) (@Iff.mp _ _ (@RTrop.le _ _ _) (@loss z _ _ _
     (@prod z X Y X' Y' a b h k) _ q))
   have qq49 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (@Tropic.spot_intro qq10 qq15 16 _ 33 rfl rfl) qq48
   have qq60 := Tropic.spot_intro qq10 qq15 1 (Tropic.Step.one qq10) 33 rfl rfl
   have qq63 := Tropic.spot_intro qq10 qq15 0 (Scale.R.val qq14 - (Scale.R.val (vol (label a) q) + Scale.R.val (vol (label b) q))) 33 rfl rfl
   have qq64 := @Iff.mp _ (¬Tropic.Cmp qq10 qq3 (Tropic.Step.one qq10) (Scale.R.val qq14 - (Scale.R.val (vol (label a) q) + Scale.R.val (vol (label b) q)))) (@Iff.refl _) w
   have qq65 := Tropic.checked qq10 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have qq67 := fun (qq1 : ¬AlmostLE qq3 qq6 qq7) => have qq39 := (fun (qq38 : ¬Tropic.Cmp qq10 qq3 (Tropic.Step.one qq10) qq12) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq38) :); have qq40 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq39) (@Tropic.Step.cmp_z qq10 qq3 _ _ (@Iff.mp _ _ (@Iff.refl _) w)) :); have qq42 := (fun (qq32 : ¬Tropic.Cmp qq10 qq33 qq12 qq13) => have qq36 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq10 qq15 3 qq13 33 rfl rfl) qq32 :); have qq37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) qq35 (Tropic.Pack.spot (Nat.pow 33 3)) qq36 :); (Tropic.Lin.finish qq10 qq15 false qq12 false
     (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ qq34 _ qq37) 0
     (@Tropic.checked qq10 qq15 _ 33 rfl rfl) qq40 :) :); have qq45 := (fun (qq31 : ¬Tropic.Good qq10 false false (Tropic.Op.sub qq10 qq12 qq11)) => have qq43 := (Tropic.Op.maxComp qq10 qq11 (Tropic.Step.zero qq10) qq31 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) qq40 qq43 :) :); have qq46 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq45) :); have qq47 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _
     (@Tropic.spot_intro qq10 qq15 11 _ 33 rfl rfl) qq46 :); have qq55 := (fun (qq52 : Tropic.Good qq10 true true qq13) => have qq53 := (Tropic.Step.sign_zero _ qq13 (Tropic.Op.maxY qq10 qq11 (Tropic.Step.zero qq10)) qq52 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) qq40 qq53 :) :); have qq57 := (fun (qq8 : ¬Tropic.Promo qq10 false qq13 (Scale.R.val qq14 - (Scale.R.val (vol (label a) q) + Scale.R.val (vol (label b) q)))) =>
     have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.Lin.ofNotPromo qq10 qq15 qq13 _ _ _ (@Tropic.spot_intro qq10 qq15 0 _ 33 rfl rfl) qq8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) qq49 :);
     have qq51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) qq47 _ qq50 :); (Tropic.Lin.finish qq10 qq15 true qq13 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro qq10 _ 3 qq13 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
     (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
     (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))))))) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))) (Tropic.Lin.plus _ _ _ _ _ qq30 _ qq51) 0 (@Tropic.checked qq10 qq15 _ 33 rfl rfl) qq55 :) :);
     have qq58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq57) :); have qq59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) qq40 :); have qq61 := (Tropic.Mag.weak _ _ _ _ _ _ qq60 _ _
     (Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl) (Classical.byContradiction qq39) (@Tropic.Step.cmp_z qq10 qq3 _ _ (@Iff.mp _ _ (@Iff.refl _) w)) (Tropic.Mag.rootMark qq10 qq3) :); have qq62 := (Tropic.Mag.plus _ _ _ _ qq61 _
     (@Tropic.Mag.plus qq10 qq15 qq3 _ (@Tropic.Mag.weak qq10 qq15 qq3 qq33 qq12 _ (Tropic.spot_intro qq10 qq15 2 qq12 33 rfl rfl) qq13 _ (Tropic.spot_intro qq10 qq15 3 qq13 33 rfl rfl) (Classical.byContradiction qq42) qq40
     (@Tropic.Mag.twoMark qq10 qq3)) _ (@Tropic.Mag.weak qq10 qq15 qq3 qq33 qq13 _ (Tropic.spot_intro qq10 qq15 3 qq13 33 rfl rfl) _ _ (@Tropic.spot_intro qq10 qq15 0 _ 33 rfl rfl) qq58 qq59 (@Tropic.Mag.twoMark qq10 qq3))) :);
     have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq63 _ _ qq60 qq64 (Tropic.Step.cmp_link _ qq33 _ _ qq58 qq59) _ qq62 qq65 :); (Tropic.Mag.finish _ _ qq66 :)
   exact Classical.byContradiction qq67)

end Straight
end Curve.Cover
end OAI.NumberTheory.RankCircuits.Square
