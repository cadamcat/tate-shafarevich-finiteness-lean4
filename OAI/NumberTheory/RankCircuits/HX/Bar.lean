-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj

/-- Self-depth through time t: colength of roll. -/
def Sub.depth (U : X.Sub) (t : G.R) := U.dim - (U.roll t).dim

theorem Sub.legal_depth : Legal (@Sub.depth G kx C _) := by unfold Sub.depth; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app
                                                              (legal_dim J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                              (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_dim J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_roll J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))

/-- Self-depth: colength of roll. -/
def depth (X : C.Obj) (t : G.R) := X.dim - (X.rollIm t).dim

theorem legal_depth : Legal (@depth G kx C _) := by unfold depth; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (legal_dim J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                                      (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  (Plot.app (Plot.app (legal_rollIm J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))

theorem Sub.depth_top (t : G.R) : (⊤ : X.Sub).depth t = X.depth t := rfl

theorem Sub.depth_ker (U : X.Sub) (t : G.R) :
    U.depth t = (U ⊓ X.rollKer t).dim := by rw [Sub.depth,Sub.dim_roll,sub_sub_cancel]

theorem depth_ker (X : C.Obj) (t : G.R) : X.depth t = (X.rollKer t).dim := by
  rw [← Sub.depth_top,Sub.depth_ker,top_inf_eq]

/-- A subspace forming a free rolling bar of length B and mass-density m:
every roll has the expected dimension. B ≥ 0; m automatically nonnegative
if B > 0. -/
structure Sub.Free (U : X.Sub) (B m : G.R) : Prop where
  nonneg : 0 ≤ B
  dim_roll (t : G.R) : (U.roll t).dim = max (B - max t 0) 0 * m

/-- A free rolling bar of length B and mass-density m. -/
abbrev Free (X : C.Obj) (B m : G.R) := (⊤ : X.Sub).Free B m

variable {s t : G.R}
namespace Sub.Free

theorem dim (h : U.Free B m) : U.dim = B * m := by
  simpa [max_eq_left h.nonneg] using h.dim_roll 0

theorem mass_nonneg (h : U.Free B m) (b : 0 < B) : 0 ≤ m := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q6 := fun (q1 : ¬0 ≤ m) => have q2 : (0 : (Scale.R G)) ≤ (Sub.dim U) := ((@dim_nonneg G kx C X U) :); have q3 : ((Sub.dim U) : (Scale.R G)) = (B * m) := ((dim h) :); have q4 : (m : (Scale.R G)) < 0 := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination q2 + q3 + (mul_pos (sub_pos.mpr b) (sub_pos.mpr q4)) : (0 : (Scale.R G)) < 0) :)
   exact Classical.byContradiction q6)

theorem depth (h : U.Free B m) (t : G.R) :
    U.depth t = min (max t 0) B * m := by
  rw [Sub.depth,h.dim,h.dim_roll]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max t 0
   let q3 := B - q2
   let q4 := B * m - max q3 0 * m
   let q5 := min q2 B
   let q6 := q5 * m
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
   let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q11 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) (@Cash.Proof.normAtom (Scale.R G) q9 m) q12
   let q14 := Cash.Proof.pre m 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 B) (@Cash.Proof.normAtom (Scale.R G) q9 m) q16
   let q18 := Cash.Proof.pre (max q3 0) 1 Cash.Proof.eps
   have q19 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (max q3 0)) (@Cash.Proof.normAtom (Scale.R G) q9 m) q20
   let q22 := Cash.Proof.pre m 1 q18
   have q23 := @Cash.Proof.cLeaf (Scale.R G) q9 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q21 q23) (@Cash.Proof.ajs _ _ _ _)
   have q25 := @Cash.Proof.cLeaf (Scale.R G) q9 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre B 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   have q28 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q24 q27) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q29 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q6) => Cash.Proof.certify _ _ _ _ q28 q7
   let q31 := Cash.Proof.pre m 1 q10
   have q32 := @Cash.Proof.cLeaf (Scale.R G) q9 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q34 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14)))
   have q35 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q13 q32) (Cash.Proof.left1 _ _ _ _ _ q33 q34)
   have q36 := fun (q30 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q4) => Cash.Proof.certify _ _ _ _ q35 q30
   have q38 := @Cash.Proof.cLeaf (Scale.R G) q9 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q41 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q42 := And.right (@Cash.Rules.min_rule (Scale.R G) q9 q2 B)
   have q43 := @Cash.Proof.cLeaf (Scale.R G) q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) q43
   have q45 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 B) q44 q45
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (And.left q42)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q51 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q3 0)
   have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (max q3 0)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q51)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
   let q58 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q61 := fun (q59 : min q2 B = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q5 _ _ _ (@Cash.Proof.normAtom _ _ q2) q44 (@Cash.Proof.ajs _ _ _ _)) q59
   have q64 := fun (q62 : min q2 B = B) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q62
   have q66 := @Cash.Proof.epsR (Scale.R G) q9 (Cash.Proof.pre B 1 Cash.Proof.eps)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q10) rfl
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@Cash.Proof.aj _ _ _ _)
   have q73 := @Cash.Proof.epsR (Scale.R G) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q68 q74 (@Cash.Proof.aj _ _ _ _)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m _ _ _ 1 q73) rfl
   have q77 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q31) rfl
   have q80 := @Cash.Proof.epsR (Scale.R G) q9 (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
   have q82 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q84 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) q84
   have q86 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 B) q85 q86
   have q88 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (max q3 0)) (Cash.Proof.normNeg _ _ _ q87 q90) (@Cash.Proof.aj _ _ _ _)
   have q92 := And.left (@Cash.Rules.max_rule (Scale.R G) q9 q3 0)
   have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 q92
   have q94 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q18)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
   have q96 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q14)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := @Cash.Proof.epsL (Scale.R G) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q98) rfl
   have q100 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q95 (Cash.Proof.mulR _ _ _ _ _ _ q97 q99 q100) (@Cash.Proof.aj _ _ _ _)
   have q105 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q43 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q22) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q115 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q10)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q125 := fun (q123 : max q3 0 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ q111 _ q87 (@Cash.Proof.normNeg _ _ _ q122 q111 (@Cash.Proof.normAtom (Scale.R G) q9 (max q3 0))
     (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true))) (@Cash.Proof.ajs _ _ _ q111)) q123
   have q128 := fun (q126 : max q3 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q111 q111 (@Cash.Proof.normZero _ _) (@Cash.Proof.normNeg _ _ _ q122 q111 (@Cash.Proof.normAtom (Scale.R G) q9
     (max q3 0)) (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true))) (@Cash.Proof.azl _ _ q111)) q126
   have q130 := @Cash.Proof.cLeaf (Scale.R G) q9 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q18) rfl
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q136 := Cash.Proof.mulL _ _ _ _ _ _ q67 q135 (@Cash.Proof.aj _ _ _ _)
   have q137 := @Cash.Proof.aj (Scale.R G) q9 q122 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)))
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q73) rfl
   have q141 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 q14)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
   have q142 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 q14)))
   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q20 (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141) q142
   have q144 := @Cash.Proof.epsR (Scale.R G) q9 (Cash.Proof.pre B 1 q14)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q144 rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q80 rfl
   have q147 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14))
   have q148 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14)))
   have q149 := Cash.Proof.mulL _ _ _ _ _ _ q112 (Cash.Proof.mulL _ _ _ _ _ _ q146 q145 q147) q148
   have q151 := And.left (@Cash.Rules.min_rule (Scale.R G) q9 q2 B)
   have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) q44 (@Cash.Proof.ajs _ _ _ _)) q151
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q98) rfl
   have q154 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
   have q156 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q32 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) q142
   have q163 := fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 q14))))) => have q108 := (fun
     (q39 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) => have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 (Cash.Proof.hmul _ _ _ _ _ q52 q39 q53) (@Cash.Proof.left0 _ _ _ _ _ _ _ q23
     (@Cash.Proof.azl _ _ _)) :); have q56 := (fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.ge q41) => have q48 := (Cash.Proof.heq _ _ q47 q40 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); have q50 := (Cash.Proof.heqMul _ _ _ q48 (Cash.Proof.mulL _ _ _ _ _ _ q16 q49 q33) :);
     have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q50 q54 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q31 _ _ (@Eq.refl Bool true)) q26 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q55 :) :); have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 (Cash.Proof.hmul _ _ _ _ _ q39 q93 q101) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q23 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q77
     (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.azl _ _ _)) :); have q104 := (fun (q57 : Cash.Proof.Holds Cash.Proof.Kind.gt q58) => have q71 := (fun
     (q65 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => have q70 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q65 q69) q57 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q43 (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q70 :) :); have q72 := (Or.resolve_right (Or.imp q61 q64 (And.right q42)) q71 :); have q78 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q72 q75)
     (Cash.Proof.mulL _ _ _ _ _ _ q12 q76 q77) :); have q83 := (Cash.Proof.heqMul _ _ _ q78 (Cash.Proof.mulL _ _ _ _ _ _ q81 q79 q82) :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q102 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q103 :) :); (Or.elim
     (Cash.Proof.branchWeak _ _ q106) q56 q104 :) :); have q161 := (fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) => have q117 := (Cash.Proof.hmul _ _ _ _ _ q109 q47
     (Cash.Proof.mulR _ _ _ _ _ _ q114 q116 q33) :); have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 q117 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q32 (@Cash.Proof.cLeaf _ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) :); have q120 := (fun (q110 : Cash.Proof.Holds Cash.Proof.Kind.ge q111) => have q113 := (Cash.Proof.heqMul _ _ _
     (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heq _ _ _ q111 q52 q110 (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true))) q20) q112 :); have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q118 q25 :);
     (Cash.Proof.hfalse q119 :) :); have q155 := (Cash.Proof.hmul _ _ _ _ _ q109 q152 (Cash.Proof.mulR _ _ _ _ _ _ q116 q153 q154) :); have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 q155 q156 :); have q159 := (fun
     (q121 : Cash.Proof.Holds Cash.Proof.Kind.gt q122) => have q132 := (fun (q129 : Cash.Proof.Holds Cash.Proof.Kind.eq q111) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q129 q121 q130) :); have q133 := (Or.resolve_right
     (Or.imp q125 q128 (And.right q51)) q132 :); have q138 := (Cash.Proof.heqMul _ _ _ q133 (Cash.Proof.mulL _ _ _ _ _ _ q134 q136 q137) :); have q150 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q138 q143) q149 :);
     have q158 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q150 q157 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q25 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q26 (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q158 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q130) q120 q159 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q38) q108 q161 :)
   have q165 := @Cash.Proof.cLeaf (Scale.R G) q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q31) rfl
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q144 rfl
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj _ _ _ _)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q96 rfl
   have q183 := Cash.Proof.mulR _ _ _ _ _ _ q181 (Cash.Proof.mulR _ _ _ _ _ _ q182 q153 q141) q142
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q115 rfl
   have q193 := Cash.Proof.mulR _ _ _ _ _ _ q191 q192 (@Cash.Proof.ajs _ _ _ _)
   have q194 := @Cash.Proof.cLeaf (Scale.R G) q9 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := Cash.Proof.both _ _ _ _ _ _ _ q194 q26 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   have q196 := @Cash.Proof.azr (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
   have q206 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q194 (@Cash.Proof.azr _ _ _)) q147) q148
   have q213 := fun (q164 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q14))))) => have q188 := (fun
     (q166 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) => have q174 := (fun (q167 : Cash.Proof.Holds Cash.Proof.Kind.ge q41) => have q168 := (Cash.Proof.heq _ _ q47 q167 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q88
     (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); have q169 := (Cash.Proof.heqMul _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q16 q49 q33) :);
     have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q169 q172) (@Cash.Proof.hadd _ _ _ _ _ _ _ q164 (@Cash.Proof.hmul _ _ _ _ q122 _ _ q52 q166 q20) (@Cash.Proof.left0 _ _ _ _ _ _ _ q25
     (@Cash.Proof.azl _ _ _))) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q32 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q173 :) :);
     have q184 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q164 (Cash.Proof.hmul _ _ _ _ _ q166 q93 q183) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q25 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q154 q26 (@Cash.Proof.azr _ _ _))
     (@Cash.Proof.azl _ _ _)) :); have q186 := (fun (q175 : Cash.Proof.Holds Cash.Proof.Kind.gt q58) => have q178 := (fun (q176 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => have q177 := (Cash.Proof.hadd _ _ _ _ _
     (Cash.Proof.heqMul _ _ _ q176 q69) q175 q106 :); (Cash.Proof.hfalse q177 :) :); have q179 := (Or.resolve_right (Or.imp q61 q64 (And.right q42)) q178 :); have q180 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q179 q75)
     (Cash.Proof.mulL _ _ _ _ _ _ q12 q76 q77) :); have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q180 q184 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q32 (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q185 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q106) q174 q186 :) :); have q211 := (fun (q189 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) =>
     have q197 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q164 (Cash.Proof.hmul _ _ _ _ _ q189 q47 q193) (Cash.Proof.left1 _ _ _ _ _ q195 q196) :); have q199 := (fun (q190 : Cash.Proof.Holds Cash.Proof.Kind.ge q111) =>
     have q198 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q122 _ _ (@Cash.Proof.heq _ _ q122 q111 q52 q190 (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true))) q20) q197 q23 :); (Cash.Proof.hfalse q198 :) :);
     have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q164 (@Cash.Proof.hmul _ _ _ _ _ _ _ q189 q152 (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q192 q99 q77)) q206 :); have q209 := (fun (q200 : Cash.Proof.Holds Cash.Proof.Kind.gt q122) =>
     have q203 := (fun (q201 : Cash.Proof.Holds Cash.Proof.Kind.eq q111) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q201 q200 q130) :); have q204 := (Or.resolve_right (Or.imp q125 q128 (And.right q51)) q203 :);
     have q205 := (Cash.Proof.heqMul _ _ _ q204 (Cash.Proof.mulL _ _ _ _ _ _ q134 q136 q137) :); have q208 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q205 q143) q207 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q23
     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q208 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q130) q199 q209 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q165) q188 q211 :)
   have q215 := fun (q1 : ¬q4 = q6) => Or.elim (Or.imp q29 q36 (Cash.Proof.neCases _ _ _ q1)) q163 q213
   exact Classical.byContradiction q215)

theorem kill (h : U.Free B m) : U.roll B = ⊥ := by
  rw [← Sub.dim_eq_zero,h.dim_roll,max_eq_left h.nonneg,sub_self,max_self,zero_mul]

theorem inf_ker (h : U.Free B m) (t : G.R) :
    U ⊓ X.rollKer t = U.roll (B - t) := by
  symm
  apply eq_of_le_of_dim_ge
  · have deeper (z : G.R) (e : B ≤ z) : U.roll z ≤ ⊥ :=
      le_trans (U.roll_anti e) (by rw [h.kill])
    refine le_inf (U.roll_le_self _) ?_
    rw [rollKer,← roll_le]
    rcases le_total t 0 with e|e
    · exact le_trans (roll_le_self ..) (deeper (B-t) (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q5 := fun (q1 : ¬B ≤ B - t) => have q2 : (t : (Scale.R G)) ≤ 0 := (e :); have q3 : ((B - t) : (Scale.R G)) < B := ((not_le.mp q1) :);
                                                            (lt_irrefl _ (by linear_combination q2 + q3 : (0 : (Scale.R G)) < 0) :)
                                                          exact Classical.byContradiction q5)))
    rcases le_total B t with g|g
    · exact le_trans (roll_mono _ (roll_le_self ..)) (deeper t g)
    rw [roll_roll _ (by (set_option backward.isDefEq.respectTransparency false in
                         have q5 := fun (q1 : ¬0 ≤ B - t) => have q2 : (t : (Scale.R G)) ≤ B := (g :); have q3 : ((B - t) : (Scale.R G)) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : (Scale.R G)) < 0) :)
                         exact Classical.byContradiction q5)) e,sub_add_cancel,h.kill]
  · rw [h.dim_roll, ← Sub.depth_ker, h.depth]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := max t 0
     let q3 := min q2 B
     let q4 := max (B - t) 0
     let q5 := B - q4
     let q6 := max q5 0
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
     have q9 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q15 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q5 0)
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q6 _ _ _ _ (@Cash.Proof.normAtom _ _ q6) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
       (And.left q15)
     have q17 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q17) rfl
     have q19 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q20) rfl
     have q23 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q23 (@Eq.refl Bool true)
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) (@Cash.Proof.normAtom (Scale.R G) q8 m) q21
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q6) (@Cash.Proof.normAtom (Scale.R G) q8 m) q18
     have q27 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps)))
     have q29 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q26 q27) q28
     have q36 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 t) q36
     let q38 := Cash.Proof.pre B 1 Cash.Proof.eps
     have q39 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q37 q39
     have q41 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) q41
     let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
     have q44 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q43
     have q45 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q43)
     have q46 := Cash.Proof.normSub _ _ _ _ _ q40 q42 (Cash.Proof.left1 _ _ _ _ _ q44 q45)
     have q48 := fun (q35 : max (B - t) 0 = B - t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q35
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q42 (@Cash.Proof.azl (Scale.R G) q8 q43)
     have q52 := fun (q49 : max (B - t) 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q49
     have q53 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 (B - t) 0)
     have q55 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q38) rfl
     have q58 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre q4 1 Cash.Proof.eps)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
     have q60 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q61 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)))
     have q62 := Cash.Proof.mulL _ _ _ _ _ _ q56 (Cash.Proof.mulL _ _ _ _ _ _ q57 q59 q60) q61
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q55) rfl
     have q64 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q8 q38)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ _ m _ _ _ 1 q58) rfl
     have q67 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q38)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
     have q68 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
       (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q38)))
     have q69 := Cash.Proof.mulL _ _ _ _ _ _ q63 (Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67) q68
     have q71 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q73 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 q38)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q73 rfl
     have q75 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
     have q77 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q38))
     have q78 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q38)))
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q72 (Cash.Proof.mulL _ _ _ _ _ _ q76 q74 q77) q78
     have q80 := And.left (@Cash.Rules.min_rule (Scale.R G) q8 q2 B)
     have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q14 _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ q3 q12 q14 (@Cash.Proof.normAtom (Scale.R G) q8 q3) q19)
       (@Cash.Proof.ajs _ _ _ q14)) q80
     have q82 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q82) rfl
     let q84 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q85 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q84)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q84))
     have q90 := @Cash.Proof.cLeaf (Scale.R G) q8 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) q90
     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
     have q93 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) q92
     have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 t) q91 q93
     have q96 := fun (q89 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q94 q89
     have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q91 (@Cash.Proof.azl (Scale.R G) q8 q92)
     have q100 := fun (q97 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 q97
     have q101 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 t 0)
     have q103 := @Cash.Proof.cLeaf (Scale.R G) q8 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q84) rfl
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q55 rfl
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj _ _ _ _)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m _ _ _ 1 q55) rfl
     have q111 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q8 q84)
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
     have q113 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q84)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q71 rfl
     have q116 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 q84)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
     have q118 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q84)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q42 q44
     have q122 := @Cash.Proof.cLeaf (Scale.R G) q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q123 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q123 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     let q125 := Cash.Proof.pre q6 1 Cash.Proof.eps
     let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
     have q127 := @Cash.Proof.aj (Scale.R G) q8 q126 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)))
     have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q6) (Cash.Proof.normNeg _ _ _ q121 q124) q127
     have q129 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 q5 0)
     have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q128 q129
     have q137 := And.right (@Cash.Rules.min_rule (Scale.R G) q8 q2 B)
     have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ B q3 _ q14 _ (@Cash.Proof.normAtom (Scale.R G) q8 B) (@Cash.Proof.normNeg _ _ q3 q12 q14 (@Cash.Proof.normAtom (Scale.R G) q8 q3) q19)
       (@Cash.Proof.ajs _ _ _ q14)) (And.left q137)
     have q139 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q38)
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
     have q141 := Cash.Proof.mulR _ _ _ _ _ _ q83 q140 (@Cash.Proof.aj _ _ _ _)
     have q142 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 q38) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q143 := @Cash.Proof.azr (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
     have q144 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps)))
     have q145 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q142 q143) q144
     have q146 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)))
       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps))))
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m _ _ _ 1 q20) rfl
     have q157 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q158 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps)))
     let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
     have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m _ _ _ 1 q20) rfl
     have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q17) rfl
     have q175 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre q3 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 (Cash.Proof.pre m 1 Cash.Proof.eps)))
     have q177 := Cash.Proof.both _ _ _ _ _ _ _ q157 q27 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q183 := fun (q181 : min q2 B = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q14 _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normNeg _ _ q3 q12 q14 (@Cash.Proof.normAtom
       (Scale.R G) q8 q3) q19) (@Cash.Proof.ajs _ _ _ q14)) q181
     have q186 := fun (q184 : min q2 B = B) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ B q3 _ q14 _ (@Cash.Proof.normAtom (Scale.R G) q8 B) (@Cash.Proof.normNeg _ _ q3 q12 q14 (@Cash.Proof.normAtom
       (Scale.R G) q8 q3) q19) (@Cash.Proof.ajs _ _ _ q14)) q184
     let q188 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
     have q190 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q191 := Cash.Proof.both _ _ _ _ _ _ _ q190 q122 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q192 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) q61
     have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) (Cash.Proof.normNeg _ _ _ q40 q191) q192
     have q194 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 (B - t) 0)
     have q195 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q193 q194
     have q196 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 t 0)
     have q197 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 t _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) q37 (@Cash.Proof.aj _ _ _ _)) q196
     let q199 := max q5 0
     have q201 := fun (q198 : q199 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q5 q6 _ q167 _ q121 (@Cash.Proof.normNeg _ _ q6 q126 q167 (@Cash.Proof.normAtom (Scale.R G) q8 q6)
       (@Cash.Proof.cLeaf _ _ q125 _ _ (@Eq.refl Bool true))) (@Cash.Proof.ajs _ _ _ q167)) q198
     have q203 := @Cash.Proof.cLeaf (Scale.R G) q8 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q204 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q6) q203
     have q205 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q204 (@Cash.Proof.azl (Scale.R G) q8 q167)
     have q207 := fun (q202 : q199 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q205 q202
     have q209 := @Cash.Proof.cLeaf (Scale.R G) q8 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q215 := @Cash.Proof.cLeaf (Scale.R G) q8 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q216 := Cash.Proof.both _ _ _ _ _ _ _ q215 q41 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q36 q216 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q218 := @Cash.Proof.azr (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q84) rfl
     have q228 := Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@Cash.Proof.aj (Scale.R G) q8 q12 q92)
     have q229 := Cash.Proof.both _ _ _ _ _ _ _ q19 q103 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q234 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q53)
     have q237 := Cash.Proof.both _ _ _ _ _ _ _ q19 q215 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q246 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) q218) (And.left q101)
     have q252 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q253 := @Cash.Proof.azr (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
     have q254 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q252 q253
     have q255 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q254 (nonneg h)
     have q256 := @Cash.Proof.aj (Scale.R G) q8 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
     have q258 := fun (q244 : Cash.Proof.Holds Cash.Proof.Kind.gt q14) => have q247 := (Cash.Proof.hadd _ _ _ _ _ q244 q246 (@Cash.Proof.aj _ _ q14 _) :); have q249 := (fun (q245 : Cash.Proof.Holds Cash.Proof.Kind.eq q188) =>
       have q248 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q188 _ _ q245 q228) q247 q229 :); (Cash.Proof.hfalse q248 :) :); have q250 := (Or.resolve_left (Or.imp q183 q186 (And.right q137)) q249 :);
       have q251 := (Cash.Proof.heqMul _ _ _ q250 (@Cash.Proof.mulL _ _ q14 _ _ q12 _ _ q226 q57 (@Cash.Proof.aj _ _ q12 _)) :); have q257 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q251
       (Cash.Proof.hadd _ _ _ _ _ q244 q255 q256) q237 :); (Cash.Proof.hfalse q257 :)
     have q261 := fun (q1 : ¬q3 * m ≤ q6 * m) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (@Cash.Proof.negLE _ _ _ _ q1) :); have q163 := (fun (q10 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre m 1 Cash.Proof.eps))) => have q88 := (Cash.Proof.hmul _ _ _ _ _ q10 q81 (Cash.Proof.mulR _ _ _ _ _ _ q83 q86 q87) :); have q131 := (Cash.Proof.hmul _ _ _ _ _ q130 q10 (@Cash.Proof.mulL _ _ q126 _ _ _ _ _ q18
       (Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67) (@Cash.Proof.ajs _ _ _ _)) :); have q132 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q131 q30 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ q27
       (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q147 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q131 (Cash.Proof.hmul _ _ _ _ _ q10 q138 q141) (Cash.Proof.right1 _ _ _ _ _ q145 q146) :);
       have q148 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q147 q30 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.left1 _ _ _ _ _ _ _ q27 q143) (@Cash.Proof.azl _ _ _)) :);
       have q150 := (fun (q136 : Cash.Proof.Holds Cash.Proof.Kind.eq q43) => have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ _ _
       (@Cash.Proof.heqMul _ _ q43 _ _ q136 q59) q66) q76) q148 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q149 :) :); have q152 := (fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.gt q12) => have q105 := (fun
       (q102 : Cash.Proof.Holds Cash.Proof.Kind.eq q92) => have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q102 (@Cash.Proof.hadd _ _ _ _ _ q12 _ q81 q34 (@Cash.Proof.left0 _ _ q14 _ q12 _ _ (@Cash.Proof.cLeaf _ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _))) q103 :); (Cash.Proof.hfalse q104 :) :); have q106 := (Or.resolve_right (Or.imp q96 q100 (And.right q101)) q105 :); have q114 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heqMul _ _ _ q106 q109) (Cash.Proof.mulL _ _ _ _ _ _ q112 q110 q113) :); have q119 := (Cash.Proof.heqMul _ _ _ q114 (Cash.Proof.mulL _ _ _ _ _ _ q117 q115 q118) :);
       have q120 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q88 q119 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _))
       (@Cash.Proof.aj _ _ _ _)) :); have q133 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q120 q132 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q68 (@Cash.Proof.azl _ _ _)) :);
       have q135 := (fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q43))) =>
       have q70 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q54 q62) q69 :); have q134 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q70 q79) q133 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q134 :) :); (Or.elim (Or.imp q48 q52 (And.right q53)) q135 q150 :) :); have q154 := (fun
       (q11 : Cash.Proof.Holds Cash.Proof.Kind.ge q12) => have q33 := (fun (q13 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => have q22 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q11 q13 q19) q21 :);
       have q31 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q22 q24) q30 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :);
       have q32 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q16 q10 q18) q31 q27 :); (Cash.Proof.hfalse q32 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ q12
       (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q33 q152 :) :); have q161 := (fun (q155 : Cash.Proof.Holds Cash.Proof.Kind.gt q14) => have q159 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q155 q10 q156) q30
       (Cash.Proof.right0 _ _ _ _ _ q157 q158) :); have q160 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q16 q10 q18) q159 q27 :); (Cash.Proof.hfalse q160 :) :); (Or.elim
       (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q154 q161 :) :); have q260 := (fun (q164 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps))) => have q179 := (fun
       (q173 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q12 q167)) => have q176 := (Cash.Proof.hmul _ _ _ _ _ q173 q164 (Cash.Proof.mulL _ _ _ _ _ _ q169 q174 q175) :);
       have q178 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q176 q30 q177 :); (Cash.Proof.hfalse q178 :) :); have q241 := (fun (q172 : Cash.Proof.Holds Cash.Proof.Kind.gt q126) => have q211 := (fun
       (q208 : Cash.Proof.Holds Cash.Proof.Kind.eq q167) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q208 q172 q209) :); have q212 := (Or.resolve_right (Or.imp q201 q207 (And.right q15)) q211 :);
       have q213 := (Cash.Proof.hadd _ _ _ _ _ q212 q172 (@Cash.Proof.left0 _ _ q167 _ q126 _ _ q209 (@Cash.Proof.azl _ _ _)) :); have q214 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q197 q213 (@Cash.Proof.left1 _ _ _ _ _ _ _ q45
       (@Cash.Proof.aj _ _ _ _)) :); have q219 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q195 q214 (Cash.Proof.right1 _ _ _ _ _ q217 q218) :); have q221 := (fun (q189 : Cash.Proof.Holds Cash.Proof.Kind.eq q92) =>
       have q220 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q189 q219 q103 :); (Cash.Proof.hfalse q220 :) :); have q222 := (Or.resolve_right (Or.imp q96 q100 (And.right q101)) q221 :); have q224 := (Cash.Proof.hadd _ _ _ _ _ q195 q212
       (@Cash.Proof.left1 _ _ _ _ _ q167 _ (@Cash.Proof.right1 _ _ q167 _ _ _ q167 q216 (@Cash.Proof.azr _ _ q167)) (@Cash.Proof.aj _ _ _ q167)) :); have q235 := (Cash.Proof.hadd _ _ _ _ _ q212 q234 (@Cash.Proof.left1 _ _ q167 _ _ _ _
       (@Cash.Proof.left1 _ _ _ q43 _ _ _ q123 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ q167 _)) :); have q239 := (fun (q180 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q14 q126)) => have q223 := (Cash.Proof.hadd _ _ _ _ _
       (Cash.Proof.heqMul _ _ _ q222 q109) q180 (@Cash.Proof.both _ _ _ _ q14 q126 q188 _ _ (@Cash.Proof.ajs _ _ _ q14) (@Cash.Proof.aj _ _ _ q126) (@Cash.Proof.aj _ _ q188 _)) :);
       have q225 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q223 q224 (@Cash.Proof.left1 _ _ q188 _ _ _ q188 (@Cash.Proof.both _ _ _ q126 _ q167 _ _ _ q190 q203 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z))
       (@Cash.Proof.azr _ _ q188)) :); have q231 := (fun (q187 : Cash.Proof.Holds Cash.Proof.Kind.eq q188) => have q230 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q187 q228) q225 q229 :);
       (Cash.Proof.hfalse q230 :) :); have q232 := (Or.resolve_left (Or.imp q183 q186 (And.right q137)) q231 :); have q233 := (Cash.Proof.heqMul _ _ _ q232 (@Cash.Proof.mulL _ _ q14 _ _ q12 _ _ q226 q57 (@Cash.Proof.aj _ _ q12 _)) :);
       have q236 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q180 q235 (@Cash.Proof.left1 _ _ q14 q126 _ _ _ (@Cash.Proof.right0 _ _ q167 _ q126 _ _ q203 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q14 _)) :);
       have q238 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q233 q236 q237 :); (Cash.Proof.hfalse q238 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ q12 q167 q14 q126 _ _ _ q19 (@Cash.Proof.cLeaf _ _ q125 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z))) q179 q239 :) :); have q243 := (fun (q165 : Cash.Proof.Holds Cash.Proof.Kind.ge q12) => have q171 := (fun (q166 : Cash.Proof.Holds Cash.Proof.Kind.ge q167) =>
       have q168 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.heqMul _ _ q126 _ _ (@Cash.Proof.heq _ _ q126 q167 q16 q166 (@Cash.Proof.cLeaf _ _ q125 _ _ (@Eq.refl Bool true))) q18) q30 (@Cash.Proof.right1 _ _ _ _ _ _ _ q27
       (@Cash.Proof.azr _ _ _)) :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q165 q164 q169) q168 q157 :); (Cash.Proof.hfalse q170 :) :); (Or.elim
       (Cash.Proof.branchWeak _ _ q209) q171 q241 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q19) q243 q258 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q9) q163 q260 :)
     exact Classical.byContradiction q261)

theorem roll (h : U.Free B m) (t : G.R) :
    (U.roll t).Free (max (B-max t 0) 0) m := by
  have e (U : X.Sub) (t : G.R) : U.roll t = U.roll (max t 0) := by
    rcases le_total t 0 with g|g
    · rw [roll_nonpos _ g,max_eq_right g,roll_zero]
    rw [max_eq_left g]
  refine ⟨le_max_right .., ?_⟩
  intro z
  rw [e _ z,e _ t,roll_roll _ (le_max_right ..) (le_max_right ..),h.dim_roll]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max t 0 + max z 0
   let q3 := max q2 0
   let q4 := B - q3
   let q5 := max q4 0
   let q6 := q5 * m
   let q7 := B - max t 0
   let q8 := max q7 0
   let q9 := q8 - max z 0
   let q10 := max q9 0
   let q11 := q10 * m
   have q13 := @Scale.instIsStrictOrderedRingR G
   let q14 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q13 }
   let q15 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q16 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q10) (@Cash.Proof.normAtom (Scale.R G) q14 m) q17
   let q19 := Cash.Proof.pre m 1 Cash.Proof.eps
   have q20 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q14 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q5) (@Cash.Proof.normAtom (Scale.R G) q14 m) q21
   let q23 := Cash.Proof.pre q5 1 q19
   have q24 := @Cash.Proof.cLeaf (Scale.R G) q14 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q22 q24) (@Cash.Proof.aj _ _ _ _)
   have q26 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q11) => Cash.Proof.certify _ _ _ _ q25 q12
   let q28 := Cash.Proof.pre m 1 q15
   have q29 := @Cash.Proof.cLeaf (Scale.R G) q14 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q32 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q18 q29) (@Cash.Proof.ajs (Scale.R G) q14 q30 q31)
   have q33 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q11 q6) => Cash.Proof.certify _ _ _ _ q32 q27
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q37 := @Cash.Proof.cLeaf (Scale.R G) q14 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q40 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q42 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 q4 0)
   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (And.left q42)
   have q44 := @Cash.Proof.cLeaf (Scale.R G) q14 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 q9 0)
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q10 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q10) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (And.left q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   have q49 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.azl (Scale.R G) q14 q36)
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q55 := Cash.Proof.pre (max z 0) 1 Cash.Proof.eps
   have q56 := @Cash.Proof.cLeaf (Scale.R G) q14 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 (max z 0)) q56
   let q58 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := @Cash.Proof.aj (Scale.R G) q14 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q8) q57 q60
   have q62 := @Cash.Proof.cLeaf (Scale.R G) q14 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf (Scale.R G) q14 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q66 := @Cash.Proof.both (Scale.R G) _ q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q64 q65 Cash.Proof.z Cash.Proof.z Cash.Proof.z q62 q63 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q10) (Cash.Proof.normNeg _ _ _ q61 q66) (@Cash.Proof.right0 _ _ q64 q65 _ _ _ (@Cash.Proof.aj _ _ _ q64) (@Cash.Proof.aj _ _ _ q65))
   have q68 := And.left (@Cash.Rules.max_rule (Scale.R G) q14 q9 0)
   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 q68
   have q70 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q14 q15)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
   have q72 := @Cash.Proof.preL (Scale.R G) _ m Cash.Proof.eps q58 q58 1 (@Cash.Proof.epsL (Scale.R G) q14 q58)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
   let q74 := Cash.Proof.pre m 1 q58
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   have q76 := Cash.Proof.mulR _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs (Scale.R G) q14 q31 q75)
   have q77 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q14 q55)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 rfl
   let q79 := Cash.Proof.node q75 q31
   let q80 := Cash.Proof.pre m 1 q55
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
   have q82 := Cash.Proof.mulR _ _ _ _ _ _ q76 q78 (@Cash.Proof.aj (Scale.R G) q14 q79 q81)
   let q83 := Cash.Proof.pre (max t 0) 1 Cash.Proof.eps
   have q84 := @Cash.Proof.cLeaf (Scale.R G) q14 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 (max t 0)) q84
   let q86 := Cash.Proof.pre B 1 Cash.Proof.eps
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   have q88 := @Cash.Proof.ajs (Scale.R G) q14 q87 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83)
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 B) q85 q88
   have q90 := @Cash.Proof.cLeaf (Scale.R G) q14 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := @Cash.Proof.cLeaf (Scale.R G) q14 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q8) (Cash.Proof.normNeg _ _ _ q89 q92) (@Cash.Proof.aj _ _ q59 _)
   have q94 := And.left (@Cash.Rules.max_rule (Scale.R G) q14 q7 0)
   have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 q94
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q97 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q14 q86)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q99 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q14 q83)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   let q101 := Cash.Proof.pre m 1 q83
   let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   let q103 := Cash.Proof.pre m 1 q86
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q105 := Cash.Proof.mulR _ _ _ _ _ _ q100 q98 (@Cash.Proof.ajs (Scale.R G) q14 q102 q104)
   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   have q107 := @Cash.Proof.aj (Scale.R G) q14 q106 (Cash.Proof.node q104 q102)
   let q111 := max q4 0
   have q112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q5) q44
   let q113 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q114 := @Cash.Proof.cLeaf (Scale.R G) q14 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q3) q114
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q113
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 B) q115 (@Cash.Proof.aj (Scale.R G) q14 q87 q116)
   have q118 := @Cash.Proof.ajs (Scale.R G) q14 (Cash.Proof.node q87 q116) q41
   have q120 := fun (q110 : q111 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q117 q112 q118) q110
   have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q14) q112 (@Cash.Proof.azl (Scale.R G) q14 q41)
   have q124 := fun (q121 : q111 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q122 q121
   have q126 := @Cash.Proof.cLeaf (Scale.R G) q14 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q40) rfl
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q86) rfl
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q113) (@Eq.refl Bool true)
   let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   have q135 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj (Scale.R G) q14 q133 q134)
   have q136 := @Cash.Proof.aj (Scale.R G) q14 q54 (Cash.Proof.node q133 q134)
   have q138 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q86)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q138 rfl
   have q140 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q113)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   let q143 := Cash.Proof.pre m 1 q113
   let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ q139 q141 (@Cash.Proof.ajs (Scale.R G) q14 q142 q144)
   have q146 := @Cash.Proof.ajs (Scale.R G) q14 q30 (Cash.Proof.node q144 q142)
   have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q3) (@Cash.Proof.normNeg _ _ q2 _ _ (@Cash.Proof.normAdd _ _ _ _ _ q65 _ (@Cash.Proof.normAtom (Scale.R G) q14 (max t 0)) (@Cash.Proof.normAtom
     (Scale.R G) q14 (max z 0)) (@Cash.Proof.aj _ _ _ q65)) (@Cash.Proof.both _ _ _ q65 _ _ _ _ _ q84 q56 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z))) (@Cash.Proof.right1 _ _ _ _ q134 _ _ (@Cash.Proof.ajs _ _ q134 _)
     (@Cash.Proof.aj _ _ _ _))
   have q149 := And.left (@Cash.Rules.max_rule (Scale.R G) q14 q2 0)
   have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q148 q149
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   have q153 := @Cash.Proof.preL (Scale.R G) _ m Cash.Proof.eps q113 q113 1 (@Cash.Proof.epsL (Scale.R G) q14 q113)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q153 (@Eq.refl Bool true)
   let q155 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   let q156 := Cash.Proof.leaf ⟨0, 1, 0⟩ q143
   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q152 q154 (@Cash.Proof.aj (Scale.R G) q14 q155 q156)
   let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   let q159 := Cash.Proof.node q155 q156
   have q160 := Cash.Proof.mulR _ _ _ _ _ _ q151 q157 (@Cash.Proof.ajs (Scale.R G) q14 q158 q159)
   have q161 := @Cash.Proof.cLeaf (Scale.R G) q14 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.left0 (Scale.R G) _ q144 q142 q156 Cash.Proof.z q142 q161 (@Cash.Proof.azl (Scale.R G) q14 q142)
   let q163 := Cash.Proof.node q142 q30
   have q164 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.node q144 q142) q30 q156 q142 q163 q162 (@Cash.Proof.aj (Scale.R G) q14 q142 q30)
   have q165 := Cash.Proof.right1 _ _ _ _ _ q164 (@Cash.Proof.aj (Scale.R G) q14 q155 q163)
   have q166 := @Cash.Proof.aj (Scale.R G) q14 (Cash.Proof.node q155 q163) q158
   have q168 := @Cash.Proof.cLeaf (Scale.R G) q14 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf (Scale.R G) q14 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := @Cash.Proof.cLeaf (Scale.R G) q14 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q171 := Cash.Proof.both _ _ _ _ _ _ _ q169 q170 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   let q172 := Cash.Proof.node q104 q36
   have q173 := @Cash.Proof.right1 (Scale.R G) _ q155 q163 q172 Cash.Proof.z q155 q171 (@Cash.Proof.azr (Scale.R G) q14 q155)
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q173 q168 (@Cash.Proof.azr (Scale.R G) q14 q155)
   have q175 := @Cash.Proof.aj (Scale.R G) q14 (Cash.Proof.node q106 q35) q155
   let q183 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q28) rfl
   have q186 := @Cash.Proof.cLeaf (Scale.R G) q14 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q190 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q192 := max q2 0
   have q194 := fun (q191 : q192 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q116 _ (@Cash.Proof.normAdd _ _ _ _ _ q65 _ (@Cash.Proof.normAtom (Scale.R G) q14 (max t 0)) (@Cash.Proof.normAtom
     (Scale.R G) q14 (max z 0)) (@Cash.Proof.aj _ _ _ q65)) q115 (@Cash.Proof.left1 _ _ _ q65 q116 _ _ (@Cash.Proof.aj _ _ q65 q116) (@Cash.Proof.aj _ _ _ _))) q191
   have q196 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q14) q115 (@Cash.Proof.azl (Scale.R G) q14 q116)
   have q198 := fun (q195 : q192 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q196 q195
   have q199 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 q2 0)
   let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   let q202 := Cash.Proof.node q201 (Cash.Proof.node q65 q116)
   have q203 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q83)
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
   have q205 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q55)
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q140 rfl
   have q208 := @Cash.Proof.mulL (Scale.R G) _ q65 q116 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q155 q156 q159 q206 q207 (@Cash.Proof.aj (Scale.R G) q14 q155 q156)
   have q209 := @Cash.Proof.mulL (Scale.R G) _ q201 (Cash.Proof.node q65 q116) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q158 q159 (Cash.Proof.node q159 q158) q204 q208 (@Cash.Proof.ajs (Scale.R G) q14 q158 q159)
   let q211 := max q9 0
   have q213 := fun (q210 : q211 = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q9 q10 _ q183 _ q61 (@Cash.Proof.normNeg _ _ q10 q190 q183 (@Cash.Proof.normAtom (Scale.R G) q14 q10)
     (@Cash.Proof.cLeaf _ _ q15 _ _ (@Eq.refl Bool true))) (@Cash.Proof.left0 _ _ q59 _ q183 _ _ (@Cash.Proof.ajs _ _ q59 q183) (@Cash.Proof.aj _ _ _ _))) q210
   have q215 := @Cash.Proof.cLeaf (Scale.R G) q14 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q216 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q10) q215
   have q217 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q14) q216 (@Cash.Proof.azl (Scale.R G) q14 q183)
   have q219 := fun (q214 : q211 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q217 q214
   have q221 := @Cash.Proof.cLeaf (Scale.R G) q14 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q55) rfl
   have q226 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q15) rfl
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q58) (@Eq.refl Bool true)
   have q228 := @Cash.Proof.mulL (Scale.R G) _ q183 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q190 q64 (Cash.Proof.node q190 q64) q226 q227 (@Cash.Proof.aj (Scale.R G) q14 q190 q64)
   have q229 := @Cash.Proof.aj (Scale.R G) q14 (Cash.Proof.node q190 q64) q65
   have q231 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q14 q58)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q231 rfl
   have q233 := @Cash.Proof.mulL (Scale.R G) _ q190 q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q35 q106 (Cash.Proof.node q106 q35) q17 q232 (@Cash.Proof.ajs (Scale.R G) q14 q35 q106)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q74) (@Eq.refl Bool true)
   have q236 := @Cash.Proof.mulL (Scale.R G) _ q106 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q75 q31 q79 q235 q184 (@Cash.Proof.aj (Scale.R G) q14 q75 q31)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q80) (@Eq.refl Bool true)
   have q238 := @Cash.Proof.mulL (Scale.R G) _ (Cash.Proof.node q106 q35) q155 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q79 q81 (Cash.Proof.node q79 q81) q236 q237 (@Cash.Proof.aj (Scale.R G) q14 q79 q81)
   have q240 := @Cash.Proof.cLeaf (Scale.R G) q14 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := @Cash.Proof.both (Scale.R G) _ q87 q116 q133 q134 Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q240 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q242 := @Cash.Proof.normNeg (Scale.R G) _ q4 (Cash.Proof.node q87 q116) (Cash.Proof.node q133 q134) q117 q241
   have q243 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q5) q242 q136
   have q244 := And.left (@Cash.Rules.max_rule (Scale.R G) q14 q4 0)
   have q245 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q243 q244
   have q249 := fun (q247 : max q7 0 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q7 q8 _ q64 _ q89 (@Cash.Proof.normNeg _ _ q8 q59 q64 (@Cash.Proof.normAtom (Scale.R G) q14 q8) q62)
     (@Cash.Proof.ajs _ _ _ q64)) q247
   have q251 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 q8) q62
   have q252 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q14) q251 (@Cash.Proof.azl (Scale.R G) q14 q64)
   have q254 := fun (q250 : max q7 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q252 q250
   have q255 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 q7 0)
   have q257 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q14) (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q258 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 (max z 0)) q257 (@Cash.Proof.azr (Scale.R G) q14 q65)
   have q259 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 z 0)
   have q260 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q258 (And.left q259)
   have q263 := @Cash.Proof.cLeaf (Scale.R G) q14 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q58) rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q83) rfl
   have q269 := Cash.Proof.mulL _ _ _ _ _ _ q268 q131 (@Cash.Proof.aj (Scale.R G) q14 q201 q133)
   have q270 := @Cash.Proof.aj (Scale.R G) q14 q59 (Cash.Proof.node q201 q133)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
   have q273 := Cash.Proof.mulL _ _ _ _ _ _ q204 q139 (@Cash.Proof.ajs (Scale.R G) q14 q158 q142)
   have q274 := @Cash.Proof.aj (Scale.R G) q14 q75 (Cash.Proof.node q142 q158)
   have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q74) rfl
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q103) rfl
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q101) (@Eq.refl Bool true)
   have q279 := @Cash.Proof.mulL (Scale.R G) _ q142 q158 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q104 q102 (Cash.Proof.node q104 q102) q277 q278 (@Cash.Proof.aj (Scale.R G) q14 q104 q102)
   have q281 := @Cash.Proof.cLeaf (Scale.R G) q14 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q282 := @Cash.Proof.left1 (Scale.R G) _ q144 q142 q104 Cash.Proof.z q144 q281 (@Cash.Proof.azr (Scale.R G) q14 q144)
   let q283 := Cash.Proof.node q144 q30
   have q284 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.node q144 q142) q30 q104 q144 q283 q282 (@Cash.Proof.aj (Scale.R G) q14 q144 q30)
   have q285 := Cash.Proof.right0 _ _ _ _ _ q284 (@Cash.Proof.aj (Scale.R G) q14 q283 q102)
   have q286 := @Cash.Proof.aj (Scale.R G) q14 q106 (Cash.Proof.node q283 q102)
   have q288 := @Cash.Proof.cLeaf (Scale.R G) q14 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q289 := Cash.Proof.right1 _ _ _ _ _ q170 (@Cash.Proof.azr (Scale.R G) q14 q144)
   let q290 := Cash.Proof.node q81 q144
   have q291 := @Cash.Proof.left1 (Scale.R G) _ q81 q36 q283 q144 q290 q289 (@Cash.Proof.aj (Scale.R G) q14 q81 q144)
   have q292 := Cash.Proof.right0 _ _ _ _ _ q291 (@Cash.Proof.aj (Scale.R G) q14 q290 q102)
   have q293 := @Cash.Proof.azl (Scale.R G) q14 (Cash.Proof.node q290 q102)
   have q295 := @Cash.Proof.cLeaf (Scale.R G) q14 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q296 := @Cash.Proof.cLeaf (Scale.R G) q14 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q297 := Cash.Proof.both _ _ _ _ _ _ _ q295 q296 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q298 := @Cash.Proof.cLeaf (Scale.R G) q14 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q299 := Cash.Proof.both _ _ _ _ _ _ _ q297 q298 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q303 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q14 (max t 0)) q257 (@Cash.Proof.azr (Scale.R G) q14 q201)
   have q304 := And.right (@Cash.Rules.max_rule (Scale.R G) q14 t 0)
   have q305 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q303 (And.left q304)
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   have q310 := @Cash.Proof.cLeaf (Scale.R G) q14 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q311 := @Cash.Proof.left1 (Scale.R G) _ q79 q81 q155 Cash.Proof.z q79 q310 (@Cash.Proof.azr (Scale.R G) q14 q79)
   have q313 := @Cash.Proof.left1 (Scale.R G) _ q75 q31 q35 Cash.Proof.z q75 q186 (@Cash.Proof.azr (Scale.R G) q14 q75)
   have q314 := @Cash.Proof.right0 (Scale.R G) _ q35 q36 q79 q75 (Cash.Proof.node q75 q36) q313 (@Cash.Proof.aj (Scale.R G) q14 q75 q36)
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q143) (@Eq.refl Bool true)
   have q319 := @Cash.Proof.right0 (Scale.R G) _ q144 q142 q156 Cash.Proof.z q142 q296 (@Cash.Proof.azl (Scale.R G) q14 q142)
   have q320 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.node q144 q142) q30 q156 q142 q163 q319 (@Cash.Proof.aj (Scale.R G) q14 q142 q30)
   have q322 := @Cash.Proof.left0 (Scale.R G) _ q142 q30 q104 Cash.Proof.z q30 q281 (@Cash.Proof.azl (Scale.R G) q14 q30)
   have q323 := @Cash.Proof.right0 (Scale.R G) _ q104 q102 q163 q30 (Cash.Proof.node q30 q102) q322 (@Cash.Proof.aj (Scale.R G) q14 q30 q102)
   have q324 := @Cash.Proof.aj (Scale.R G) q14 q106 (Cash.Proof.node q30 q102)
   have q334 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q35 q36)) => have q180 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) =>
     have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q34 (Cash.Proof.hmul _ _ _ _ _ q47 q38 q48) q49 :); have q52 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.ge q41) => have q45 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heq _ _ q43 q39 q44) q21 :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q50 q24 :); (Cash.Proof.hfalse q51 :) :); have q108 := (Cash.Proof.hmul _ _ _ _ _ q38 q95
     (Cash.Proof.mulR _ _ _ _ _ _ q96 q105 q107) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q108 q34 (@Cash.Proof.both _ _ q106 _ q35 q36 _ _ _ (@Cash.Proof.aj _ _ q106 q35) (@Cash.Proof.left0 _ _ q104 q102 q36 _ _
     (@Cash.Proof.aj _ _ q104 q36) (@Cash.Proof.aj _ _ _ q102)) (@Cash.Proof.aj _ _ _ _)) :); have q178 := (fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.gt q54) => have q128 := (fun (q125 : Cash.Proof.Holds Cash.Proof.Kind.eq q41) =>
     Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q125 q53 q126) :); have q129 := (Or.resolve_right (Or.imp q120 q124 (And.right q42)) q128 :); have q137 := (Cash.Proof.heqMul _ _ _ q129 (Cash.Proof.mulL _ _ _ _ _ _ q130 q135 q136) :);
     have q147 := (Cash.Proof.heqMul _ _ _ q137 (Cash.Proof.mulL _ _ _ _ _ _ q21 q145 q146) :); have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q147 (Cash.Proof.hmul _ _ _ _ _ q38 q150 q160)
     (Cash.Proof.right0 _ _ _ _ _ q165 q166) :); have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q109 q167 (Cash.Proof.left1 _ _ _ _ _ q174 q175) :);
     have q177 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q69 q82) q176 (@Cash.Proof.both _ _ q79 q81 _ q155 _ _ _ (@Cash.Proof.both _ _ q75 q31 q106 q35 _ _ _
     (@Cash.Proof.cLeaf _ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q80 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
     (Scale.R G) q14 Cash.Proof.z)) :); (Cash.Proof.hfalse q177 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q126) q52 q178 :) :); have q332 := (fun (q181 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) =>
     have q188 := (fun (q182 : Cash.Proof.Holds Cash.Proof.Kind.ge q183) => have q185 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ q35 (@Cash.Proof.heq _ _ _ q183 q47 q182 (@Cash.Proof.cLeaf _ _ q15 _ _
     (@Eq.refl Bool true))) q17) q184 :); have q187 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q185 (@Cash.Proof.hadd _ _ _ _ _ q30 q35 q34 (@Cash.Proof.hmul _ _ _ _ q54 _ q30 q43 q181 q21) (@Cash.Proof.left1 _ _ q35 q36 q30 _ q35 q170
     (@Cash.Proof.azr _ _ q35))) q186 :); (Cash.Proof.hfalse q187 :) :); have q246 := (Cash.Proof.hmul _ _ _ _ _ q245 q181 (Cash.Proof.mulL _ _ _ _ _ _ q21 q145 q146) :); have q307 := (@Cash.Proof.hmul
     (Scale.R G) _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q201 q158 q181 q305 q306 :); have q309 := (@Cash.Proof.hmul (Scale.R G) _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.leaf
     ⟨1, 0, 0⟩ q19) q65 q155 q181 q260 q308 :); have q330 := (fun (q189 : Cash.Proof.Holds Cash.Proof.Kind.gt q190) => have q223 := (fun (q220 : Cash.Proof.Holds Cash.Proof.Kind.eq q183) => Cash.Proof.hfalse
     (Cash.Proof.hadd _ _ _ _ _ q220 q189 q221) :); have q224 := (Or.resolve_right (Or.imp q213 q219 (And.right q46)) q223 :); have q230 := (Cash.Proof.heqMul _ _ _ q224 (Cash.Proof.mulL _ _ _ _ _ _ q228 q225 q229) :);
     have q234 := (Cash.Proof.heqMul _ _ _ q230 (Cash.Proof.mulL _ _ _ _ _ _ q233 q206 q175) :); have q239 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q234 q238) q34 (@Cash.Proof.both _ _ q79 q81 q35 q36 q75 _ _
     (@Cash.Proof.left1 _ _ q75 q31 q35 _ q75 q186 (@Cash.Proof.azr _ _ q75)) (@Cash.Proof.aj _ _ q81 q36) (@Cash.Proof.aj _ _ q75 _)) :); have q261 := (Cash.Proof.hadd _ _ _ _ _ q189 q224 (@Cash.Proof.right0 _ _ _ _ q190 q59 _
     (@Cash.Proof.right0 _ _ q183 q59 q190 _ q59 q215 (@Cash.Proof.azl _ _ q59)) q60) :); have q262 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q260 q261 (@Cash.Proof.right1 _ _ q59 _ q65 _ q59 q56 (@Cash.Proof.azr _ _ q59)) :);
     have q265 := (fun (q256 : Cash.Proof.Holds Cash.Proof.Kind.eq q64) => have q264 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q256 q262 q263 :); (Cash.Proof.hfalse q264 :) :); have q266 := (Or.resolve_right (Or.imp q249 q254
     (And.right q255)) q265 :); have q271 := (Cash.Proof.heqMul _ _ _ q266 (Cash.Proof.mulL _ _ _ _ _ _ q267 q269 q270) :); have q275 := (Cash.Proof.heqMul _ _ _ q271 (Cash.Proof.mulL _ _ _ _ _ _ q272 q273 q274) :);
     have q280 := (Cash.Proof.heqMul _ _ _ q275 (Cash.Proof.mulL _ _ _ _ _ _ q276 q279 q107) :); have q287 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q246 q280 (Cash.Proof.right1 _ _ _ _ _ q285 q286) :);
     have q294 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q239 q287 (Cash.Proof.both _ _ _ _ _ _ _ q288 q292 q293) :); have q301 := (fun (q200 : Cash.Proof.Holds Cash.Proof.Kind.eq q202) =>
     have q300 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q200 q209) q294 q299 :); (Cash.Proof.hfalse q300 :) :); have q312 := (@Cash.Proof.hadd (Scale.R G) _ Cash.Proof.Kind.eq Cash.Proof.Kind.ge
     (Cash.Proof.node q79 q81) q155 q79 (Cash.Proof.heqMul _ _ _ q234 q238) q309 q311 :); have q315 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q312 q34 q314 :); have q328 := (fun (q302 : Cash.Proof.Holds Cash.Proof.Kind.eq q116) =>
     have q316 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q302 q132) q141 :); have q318 := (@Cash.Proof.heqMul (Scale.R G) _ q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q156 q316 q317 :);
     have q321 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q318 q246 q320 :); have q325 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q321 q280 (Cash.Proof.right1 _ _ _ _ _ q323 q324) :);
     have q326 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q315 q325 (@Cash.Proof.both _ _ q75 q36 q106 _ _ q102 q102 q288 (@Cash.Proof.right0 _ _ q30 q102 q36 _ q102 q170 (@Cash.Proof.azl _ _ q102))
     (@Cash.Proof.azl _ _ q102)) :); have q327 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q307 q326 q298 :); (Cash.Proof.hfalse q327 :) :); (Or.elim (Or.imp q194 q198 (And.right q199)) q301 q328 :) :); (Or.elim
     (Cash.Proof.branchWeak _ _ q221) q188 q330 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q37) q180 q332 :)
   have q336 := @Cash.Proof.cLeaf (Scale.R G) q14 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q23) rfl
   have q341 := Cash.Proof.left0 _ _ _ _ _ q186 (@Cash.Proof.azl (Scale.R G) q14 q30)
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q348 := @Cash.Proof.mulR (Scale.R G) _ q190 q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q35 q106 (Cash.Proof.node q106 q35) q346 q347 (@Cash.Proof.ajs (Scale.R G) q14 q35 q106)
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 rfl
   have q352 := Cash.Proof.mulR _ _ _ _ _ _ q306 q351 (@Cash.Proof.ajs (Scale.R G) q14 q158 q142)
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 rfl
   have q364 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
   have q365 := @Cash.Proof.mulR (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) q134 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q81 q144 q290 q363 q364 (@Cash.Proof.aj (Scale.R G) q14 q81 q144)
   have q366 := Cash.Proof.mulR _ _ _ _ _ _ q362 q365 (@Cash.Proof.ajs (Scale.R G) q14 q102 q290)
   have q367 := @Cash.Proof.left0 (Scale.R G) _ q156 q104 q144 Cash.Proof.z q104 q296 (@Cash.Proof.azl (Scale.R G) q14 q104)
   have q368 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.node q156 q104) q36 q144 q104 q172 q367 (@Cash.Proof.aj (Scale.R G) q14 q104 q36)
   have q369 := Cash.Proof.right1 _ _ _ _ _ q368 (@Cash.Proof.aj (Scale.R G) q14 q81 q172)
   have q370 := @Cash.Proof.aj (Scale.R G) q14 (Cash.Proof.node q81 q172) q102
   have q372 := Cash.Proof.both _ _ _ _ _ _ _ q281 q24 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q373 := @Cash.Proof.right1 (Scale.R G) _ q81 q172 q163 Cash.Proof.z q81 q372 (@Cash.Proof.azr (Scale.R G) q14 q81)
   have q374 := @Cash.Proof.both (Scale.R G) _ q163 q158 (Cash.Proof.node q81 q172) q102 q81 Cash.Proof.z q81 q373 q298 (@Cash.Proof.azr (Scale.R G) q14 q81)
   have q375 := Cash.Proof.left1 _ _ _ _ _ q374 (@Cash.Proof.aj (Scale.R G) q14 q79 q81)
   have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   have q385 := @Cash.Proof.left1 (Scale.R G) _ q31 q30 q36 Cash.Proof.z q31 q24 (@Cash.Proof.azr (Scale.R G) q14 q31)
   have q391 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q14 q143) rfl
   have q392 := @Cash.Proof.mulL (Scale.R G) _ q155 q156 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q81 q144 q290 q237 q391 (@Cash.Proof.aj (Scale.R G) q14 q81 q144)
   have q393 := @Cash.Proof.mulL (Scale.R G) _ q159 q158 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q290 q102 (Cash.Proof.node q290 q102) q392 q278 (@Cash.Proof.aj (Scale.R G) q14 q290 q102)
   have q411 := @Cash.Proof.left1 (Scale.R G) _ q156 q104 q142 Cash.Proof.z q156 q169 (@Cash.Proof.azr (Scale.R G) q14 q156)
   let q412 := Cash.Proof.node q156 q36
   have q413 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.node q156 q104) q36 q142 q156 q412 q411 (@Cash.Proof.aj (Scale.R G) q14 q156 q36)
   have q414 := Cash.Proof.right0 _ _ _ _ _ q413 (@Cash.Proof.aj (Scale.R G) q14 q412 q158)
   have q415 := @Cash.Proof.aj (Scale.R G) q14 q75 (Cash.Proof.node q412 q158)
   have q417 := @Cash.Proof.cLeaf (Scale.R G) q14 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q418 := Cash.Proof.right1 _ _ _ _ _ q24 (@Cash.Proof.azr (Scale.R G) q14 q156)
   have q419 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.aj (Scale.R G) q14 q155 q156)
   have q420 := @Cash.Proof.right0 (Scale.R G) _ q412 q158 (Cash.Proof.node q155 q30) q159 (Cash.Proof.node q159 q158) q419 (@Cash.Proof.aj (Scale.R G) q14 q159 q158)
   have q421 := @Cash.Proof.azl (Scale.R G) q14 (Cash.Proof.node q159 q158)
   have q423 := Cash.Proof.both _ _ _ _ _ _ _ q310 q161 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q424 := Cash.Proof.both _ _ _ _ _ _ _ q423 q168 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)
   have q438 := fun (q335 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q31 q30)) => have q380 := (fun (q337 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) =>
     have q342 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q335 (Cash.Proof.hmul _ _ _ _ _ q47 q337 q17) q341 :); have q344 := (fun (q338 : Cash.Proof.Holds Cash.Proof.Kind.ge q41) => have q339 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heq _ _ q43 q338 q44) q21 :); have q343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q339 q340) q342 q170 :); (Cash.Proof.hfalse q343 :) :); have q349 := (Cash.Proof.hmul _ _ _ _ _ q337 q69
     (Cash.Proof.mulR _ _ _ _ _ _ q348 q308 q175) :); have q353 := (Cash.Proof.hmul _ _ _ _ _ q337 q95 (Cash.Proof.mulR _ _ _ _ _ _ q350 q352 q274) :); have q354 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q353 q335
     (@Cash.Proof.both _ _ q75 _ q31 q30 q79 _ _ (@Cash.Proof.aj (Scale.R G) q14 q75 q31) (@Cash.Proof.left0 _ _ q142 q158 q30 q163 _ (@Cash.Proof.aj (Scale.R G) q14 q142 q30) (@Cash.Proof.aj _ _ q163 q158)) (@Cash.Proof.aj _ _ q79 _)) :);
     have q378 := (fun (q345 : Cash.Proof.Holds Cash.Proof.Kind.gt q54) => have q357 := (fun (q355 : Cash.Proof.Holds Cash.Proof.Kind.eq q41) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q355 q345 q126) :); have q358 := (Or.resolve_right
     (Or.imp q120 q124 (And.right q42)) q357 :); have q359 := (Cash.Proof.heqMul _ _ _ q358 (Cash.Proof.mulL _ _ _ _ _ _ q130 q135 q136) :); have q360 := (Cash.Proof.heqMul _ _ _ q359 (Cash.Proof.mulL _ _ _ _ _ _ q21 q145 q146) :);
     have q361 := (Cash.Proof.heqMul _ _ _ q360 (@Cash.Proof.mulL _ _ _ q30 _ _ q36 _ (@Cash.Proof.mulL _ _ q144 q142 _ q156 q104 _ q317 q277 (@Cash.Proof.aj _ _ q156 q104)) q340 (@Cash.Proof.aj _ _ _ q36)) :);
     have q371 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q361 (Cash.Proof.hmul _ _ _ _ _ q337 q150 q366) (Cash.Proof.right0 _ _ _ _ _ q369 q370) :);
     have q376 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q354 q371 q375 :); have q377 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q349 q376 (@Cash.Proof.both _ _ _ q155 q79 q81 _ _ _
     (@Cash.Proof.both _ _ q106 q35 q75 q31 _ _ _ (@Cash.Proof.cLeaf _ _ q74 _ _ (@Eq.refl Bool true)) q29 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)) q295 (@Cash.Proof.azl (Scale.R G) q14 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q377 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q126) q344 q378 :) :); have q436 := (fun (q381 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) => have q386 := (@Cash.Proof.hadd
     (Scale.R G) _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge (Cash.Proof.node q31 q30) q36 q31 q335 (Cash.Proof.hmul _ _ _ _ _ q43 q381 q384) q385 :); have q388 := (fun (q382 : Cash.Proof.Holds Cash.Proof.Kind.ge q183) =>
     have q383 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q47 q382 q215) q17 :); have q387 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q383 q386 q29 :); (Cash.Proof.hfalse q387 :) :);
     have q402 := (Cash.Proof.hmul _ _ _ _ _ q245 q381 (@Cash.Proof.mulL _ _ q54 _ _ q36 _ _ q384 (@Cash.Proof.mulL _ _ q133 q134 _ q104 q156 _ (@Cash.Proof.mLeaf _ _ q86 q19 q103 _ _ _ q138 (@Eq.refl Bool true))
     (@Cash.Proof.mLeaf _ _ q113 q19 q143 _ _ _ q140 (@Eq.refl Bool true)) (@Cash.Proof.ajs _ _ q104 q156)) (@Cash.Proof.ajs _ _ q36 _)) :); have q434 := (fun (q389 : Cash.Proof.Holds Cash.Proof.Kind.gt q190) => have q397 := (fun
     (q395 : Cash.Proof.Holds Cash.Proof.Kind.eq q183) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q395 q389 q221) :); have q398 := (Or.resolve_right (Or.imp q213 q219 (And.right q46)) q397 :); have q399 := (Cash.Proof.heqMul _ _ _ q398
     (Cash.Proof.mulL _ _ _ _ _ _ q228 q225 q229) :); have q400 := (Cash.Proof.heqMul _ _ _ q399 (Cash.Proof.mulL _ _ _ _ _ _ q233 q206 q175) :); have q401 := (Cash.Proof.hadd _ _ _ _ _ q400 q335
     (@Cash.Proof.both _ _ _ q155 q31 q30 q106 _ _ (@Cash.Proof.left1 _ _ q106 q35 q31 _ q106 q29 (@Cash.Proof.azr _ _ q106)) (@Cash.Proof.aj _ _ q155 q30) (@Cash.Proof.aj _ _ q106 _)) :); have q404 := (Cash.Proof.hadd _ _ _ _ _ q389 q398
     (@Cash.Proof.right0 _ _ _ _ q190 q59 _ (@Cash.Proof.right0 _ _ q183 q59 q190 _ q59 q215 (@Cash.Proof.azl _ _ q59)) q60) :); have q405 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q260 q404 (@Cash.Proof.right1 _ _ q59 _ q65 _ q59 q56
     (@Cash.Proof.azr _ _ q59)) :); have q407 := (fun (q403 : Cash.Proof.Holds Cash.Proof.Kind.eq q64) => have q406 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q403 q405 q263 :); (Cash.Proof.hfalse q406 :) :);
     have q408 := (Or.resolve_right (Or.imp q249 q254 (And.right q255)) q407 :); have q409 := (Cash.Proof.heqMul _ _ _ q408 (Cash.Proof.mulL _ _ _ _ _ _ q267 q269 q270) :); have q410 := (Cash.Proof.heqMul _ _ _ q409
     (Cash.Proof.mulL _ _ _ _ _ _ q272 q273 q274) :); have q416 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q402 q410 (Cash.Proof.right1 _ _ _ _ _ q414 q415) :);
     have q422 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q401 q416 (Cash.Proof.both _ _ _ _ _ _ _ q417 q420 q421) :); have q426 := (fun (q390 : Cash.Proof.Holds Cash.Proof.Kind.eq q202) =>
     have q394 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q390 q209) q393 :); have q425 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q394 q422 q424 :); (Cash.Proof.hfalse q425 :) :);
     have q428 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hadd _ _ _ _ _ q81 _ q400 (@Cash.Proof.hmul _ _ _ _ _ q65 q81 q381 q260 q78) (@Cash.Proof.left1 _ _ _ q155 q81 _ _ q295 (@Cash.Proof.azr _ _ _))) q335
     (@Cash.Proof.right0 _ _ q31 q30 _ q106 _ (@Cash.Proof.left1 _ _ q106 q35 q31 _ q106 q29 (@Cash.Proof.azr _ _ q106)) (@Cash.Proof.aj _ _ q106 q30)) :); have q432 := (fun (q427 : Cash.Proof.Holds Cash.Proof.Kind.eq q116) =>
     have q429 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hadd _ _ _ _ q144 _ q172 (@Cash.Proof.heqMul _ _ q134 _ q144 (@Cash.Proof.heqMul _ _ q116 _ q134 q427 q132) q141) q402 (@Cash.Proof.right0 _ _ _ q36 q144 q104 q172
     (@Cash.Proof.right0 _ _ q156 q104 q144 _ q104 q161 (@Cash.Proof.azl (Scale.R G) q14 q104)) (@Cash.Proof.aj (Scale.R G) q14 q104 q36))) q410 (@Cash.Proof.right1 _ _ q75 _ q172 _ _ (@Cash.Proof.right0 _ _ q142 q158 q172 q36 _
     (@Cash.Proof.left0 _ _ q104 q36 q142 _ q36 q169 (@Cash.Proof.azl (Scale.R G) q14 q36)) (@Cash.Proof.aj _ _ q36 q158)) (@Cash.Proof.aj _ _ q75 _)) :); have q430 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q428 q429
     (@Cash.Proof.both _ _ q106 q30 q75 _ _ q158 q158 q417 (@Cash.Proof.right0 _ _ q36 q158 q30 _ q158 q24 (@Cash.Proof.azl _ _ q158)) (@Cash.Proof.azl _ _ q158)) :); have q431 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q381 q305 q100) q430 q168 :); (Cash.Proof.hfalse q431 :) :); (Or.elim (Or.imp q194 q198 (And.right q199)) q426 q432 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q221) q388 q434 :) :);
     (Or.elim (Cash.Proof.branchWeak _ _ q336) q380 q436 :)
   have q440 := fun (q1 : ¬q6 = q11) => Or.elim (Or.imp q26 q33 (Cash.Proof.neCases _ _ _ q1)) q334 q438
   exact Classical.byContradiction q440)

end Sub.Free

namespace Free

theorem dim (h : X.Free B m) : X.dim = B * m := Sub.Free.dim h

theorem dim_rollIm (h : X.Free B m) (t : G.R) :
    (X.rollIm t).dim = max (B - max t 0) 0 * m := h.dim_roll t

theorem depth (h : X.Free B m) (t : G.R) :
    X.depth t = min (max t 0) B * m := Sub.Free.depth h t

theorem kill (h : X.Free B m) : X.rollIm B = ⊥ := Sub.Free.kill h

theorem ker (h : X.Free B m) (t : G.R) : X.rollKer t = X.rollIm (B - t) := by
  simpa only [top_inf_eq] using! h.inf_ker t

theorem im (h : X.Free B m) (t : G.R) : X.rollIm t = X.rollKer (B - t) := by
  rw [h.ker,sub_sub_cancel]

end Free

namespace Sub.Free

/-- Free subbars inherit ambient suffix filtration. -/
theorem inf_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U ⊓ X.rollIm t = U.roll t := by
  rw [h.im,u.inf_ker,sub_sub_cancel]

theorem leak_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U.leak (X.rollIm t) = min (max t 0) B * m := by
  rw [leak, u.inf_rollIm h, ← u.depth, Sub.depth]

end Sub.Free
end Obj
end OAI.NumberTheory.RankCircuits.HX
