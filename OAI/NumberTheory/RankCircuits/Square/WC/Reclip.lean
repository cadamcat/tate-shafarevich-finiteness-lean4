-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable (a b) [C.Compact] {k l : t.Speed}

/-- Change of normalising constant from `l` (default fastest) to `k`. -/
def bump (k : t.Speed) (l : t.Speed := t.fast) : G.R :=
  a.clip ⊥ k - a.clip ⊥ l

theorem legal_bump : Legal (@bump G _ C _ H t W) := by unfold bump; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                         (Plot.app (Scale.legal_sub J_4) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_clip J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                         (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                         (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                                                         (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Sub.legal_bot J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                         (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app
                                                         (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_clip J_4) (Plot.app
  (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Sub.legal_bot J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) ‹Plot x_4›)

theorem clip_mono (h : k.rate ≤ l.rate) (U : X.Sub) :
    a.clip U l ≤ a.clip U k := by
  obtain ⟨V,hv⟩ := a.best U l
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q7 := fun (q1 : ¬clip a U l ≤ clip a U k) => have q2 : (0 : (Scale.R G)) ≤ (Sub.delta U V) := ((@Sub.delta_nonneg G κC C X U V) :); have q3 : ((clip a U k) : (Scale.R G)) < (clip a U l) := ((not_le.mp q1) :);
     have q4 : ((mark a V - k.rate * Sub.delta U V) : (Scale.R G)) ≤ (clip a U k) := ((@le_clip _ _ _ κH H t W X X' a qi1 U V k) :); have q5 : ((clip a U l) : (Scale.R G)) = (mark a V - l.rate * Sub.delta U V) := ((Best.clip hv) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q2)) + q3 + q4 + q5 : (0 : (Scale.R G)) < 0) :)
   exact Classical.byContradiction q7)

theorem bump_nonneg (h : k.rate ≤ l.rate) : 0 ≤ a.bump k l :=
  sub_nonneg.mpr (a.clip_mono h ⊥)

/-- Penalised degree is bounded by re-clipped degree plus bump. -/
theorem le_reclip (h : k.rate ≤ l.rate) (U V : X.Sub) :
    a.d V l - k.rate * U.delta V ≤ a.d U k + a.bump k l := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := d a V l - k.rate * Sub.delta U V
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   let q5 := Cash.Proof.pre (clip a V l) (nat_lit 1) Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R G) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V l)) q6
   let q8 := Cash.Proof.pre (clip a V k) (nat_lit 1) Cash.Proof.eps
   have q9 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q10 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V k)) q7 q9
   have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 (@clip_mono _ _ _ κH H _ W X X' a qi1 _ _ h V)
   have q12 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.delta U V)
   have q13 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps)
   have q14 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q4 k.rate _ _ _ 1 q13) rfl
   have q15 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 k.rate) q12 q14
   let q16 := Cash.Proof.pre k.rate (nat_lit 1) (Cash.Proof.pre (Sub.delta U V) (nat_lit 1) Cash.Proof.eps)
   have q17 := @Cash.Proof.cLeaf (Scale.R G) q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q18 := Cash.Proof.pre (clip a ⊥ l) (nat_lit 1) Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf (Scale.R G) q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a ⊥ l)) q19
   let q21 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q5
   let q22 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q18
   have q23 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V l)) q20 (@Cash.Proof.ajs (Scale.R G) q4 q21 q22)
   let q24 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q16
   have q25 := @Cash.Proof.aj (Scale.R G) q4 q22 (Cash.Proof.node q24 q21)
   have q26 := @Cash.Proof.left1 _ q4 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q21 q24) q25
   have q27 := @Cash.Proof.normSub _ q4 _ _ _ _ _ q23 (@Cash.Proof.normNeg _ q4 _ _ _ q15 q17) q26
   let q28 := Cash.Proof.pre (clip a ⊥ k) (nat_lit 1) Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf (Scale.R G) q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a ⊥ k)) q29
   let q31 := Cash.Proof.pre (clip a U k) (nat_lit 1) Cash.Proof.eps
   let q32 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q31
   have q33 := @Cash.Proof.ajs (Scale.R G) q4 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
   have q34 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a U k)) q30 q33
   have q35 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q22
   have q36 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a ⊥ k)) q20 q35
   have q37 := @Cash.Proof.cLeaf (Scale.R G) q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.right1 (Scale.R G) q4 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) Cash.Proof.z q22 q37 (@Cash.Proof.azr (Scale.R G) q4 q22)
   have q39 := @Cash.Proof.left0 _ q4 _ _ _ _ _ q38 (@Cash.Proof.aj (Scale.R G) q4 q22 q32)
   have q40 := @Cash.Proof.cLeaf (Scale.R G) q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := @Cash.Proof.cLeaf (Scale.R G) q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q43 := @Cash.Proof.normNeg _ q4 (d a U k + (clip a ⊥ k - clip a ⊥ l)) _ _ (@Cash.Proof.normAdd _ q4 _ _ _ _ _ q34 q36 q39) q42
   have q44 := @Cash.Proof.ajs (Scale.R G) q4 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   let q45 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q31) q21
   have q46 := @Cash.Proof.left1 _ q4 _ _ _ _ _ q44 (@Cash.Proof.aj (Scale.R G) q4 q24 q45)
   have q47 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.node q24 q45)
   have q48 := @Cash.Proof.normSub _ q4 q2 _ _ _ _ q27 q43 (@Cash.Proof.both _ q4 _ _ _ _ _ _ _ q40 q46 q47)
   let q50 := clip a U k - clip a V k
   let q51 := Cash.Proof.pre |q50| (nat_lit 1) Cash.Proof.eps
   have q52 := @Cash.Proof.cLeaf (Scale.R G) q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (|q50|)) q52
   let q54 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q16
   have q55 := @Cash.Proof.aj (Scale.R G) q4 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q56 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q4 _ _ _ _ _ q15 q53 q55) (@clip_lip _ _ _ κH H t W X X' a qi1 U V k)
   have q57 := @Cash.Proof.cLeaf (Scale.R G) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V k)) q57
   let q59 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
   have q60 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a U k)) q58 (@Cash.Proof.ajs (Scale.R G) q4 q32 q59)
   have q61 := @Cash.Proof.cLeaf (Scale.R G) q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q61 q41 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q63 := @Cash.Proof.cLeaf (Scale.R G) q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q57 q63 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q65 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normNeg _ q4 _ _ _ q60 q62) q64
   let q66 := Cash.Proof.node q59 q32
   have q67 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q66
   have q68 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (|q50|)) q65 q67
   have q69 := And.right (@Cash.Rules.abs_rule (Scale.R G) q4 q50)
   have q70 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q68 (And.left (And.right q69))
   have q71 := @Cash.Proof.cLeaf (Scale.R G) q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.left1 (Scale.R G) q4 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) Cash.Proof.z q54 q71 (@Cash.Proof.azr (Scale.R G) q4 q54)
   have q73 := @Cash.Proof.right0 _ q4 _ _ _ _ _ q72 (@Cash.Proof.aj (Scale.R G) q4 q54 q66)
   have q74 := @Cash.Proof.cLeaf (Scale.R G) q4 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := @Cash.Proof.left0 (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) q21 q32 Cash.Proof.z q21 q63 (@Cash.Proof.azl (Scale.R G) q4 q21)
   have q76 := @Cash.Proof.right1 _ q4 _ _ _ _ _ q75 (@Cash.Proof.aj (Scale.R G) q4 q59 q21)
   have q77 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.node q59 q21)
   have q79 := @Cash.Proof.cLeaf (Scale.R G) q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q57 q79 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q82 := fun (q1 : ¬q2 ≤ d a U k + bump a k l) => have q49 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q48 (Cash.Proof.negLE _ _ _ q1) :); have q78 := (@Cash.Proof.hadd _ q4 _ Cash.Proof.Kind.ge _ _ _ q49
     (@Cash.Proof.hadd _ q4 _ _ _ _ _ q56 q70 q73) (@Cash.Proof.both _ q4 _ _ _ _ _ _ _ q74 q76 q77) :); have q81 := (@Cash.Proof.hadd _ q4 _ Cash.Proof.Kind.gt _ _ _ q11 q78 q80 :); (@Cash.Proof.hfalse _ q4 q81 :)
   exact Classical.byContradiction q82)

/-- Exact recovery. -/
theorem Best.reclip {a : W.Bundle X X'} {U V : X.Sub} (hv : a.Best U V k)
    (h : k.rate ≤ l.rate) :
    a.d U k + a.bump k l = a.d V l - k.rate * U.delta V := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := d a U k + bump a k l
   let q3 := d a V l - k.rate * Sub.delta U V
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R G) q5 (Bundle.clip a V l)
   let q7 := Cash.Proof.pre (mark a V) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (mark a V)) q8
   let q10 := Cash.Proof.pre (Bundle.clip a V l) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q12 := @Cash.Proof.ajs (Scale.R G) q5 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q13 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q9 q12) (@mark_le_clip _ _ _ κH H t W X X' a qi1 V l)
   have q15 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.delta U V)
   have q16 := @Cash.Proof.epsL (Scale.R G) q5 (Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.rate _ _ _ 1 q16) rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 k.rate) q15 q17
   let q19 := Cash.Proof.pre k.rate 1 (Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps)
   have q20 := @Cash.Proof.cLeaf (Scale.R G) q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := @Cash.Proof.normAtom (Scale.R G) q5 (Bundle.clip a ⊥ l)
   let q22 := Cash.Proof.pre (Bundle.clip a ⊥ l) 1 Cash.Proof.eps
   have q23 := @Cash.Proof.cLeaf (Scale.R G) q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   have q25 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q21 q23) (@Cash.Proof.ajs (Scale.R G) q5 q11 q24)
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q27 := @Cash.Proof.aj (Scale.R G) q5 q24 (Cash.Proof.node q26 q11)
   have q28 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q11 q26) q27
   have q29 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q18 q20) q28
   have q30 := @Cash.Proof.normAtom (Scale.R G) q5 (Bundle.clip a U k)
   have q31 := @Cash.Proof.normAtom (Scale.R G) q5 (Bundle.clip a ⊥ k)
   let q32 := Cash.Proof.pre (Bundle.clip a ⊥ k) 1 Cash.Proof.eps
   have q33 := @Cash.Proof.cLeaf (Scale.R G) q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q34 := Cash.Proof.pre (Bundle.clip a U k) 1 Cash.Proof.eps
   have q35 := @Cash.Proof.ajs (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q36 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q31 q33) q35
   have q37 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q21 q23) (@Cash.Proof.ajs _ _ _ q24)
   have q38 := @Cash.Proof.cLeaf (Scale.R G) q5 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q39 := @Cash.Proof.right1 (Scale.R G) _ q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) Cash.Proof.z q24 q38 (@Cash.Proof.azr (Scale.R G) q5 q24)
   have q40 := @Cash.Proof.aj (Scale.R G) q5 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q41 := Cash.Proof.normAdd _ _ _ _ _ q36 q37 (Cash.Proof.left0 _ _ _ _ _ q39 q40)
   have q42 := @Cash.Proof.cLeaf (Scale.R G) q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf (Scale.R G) q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   let q45 := d a U k + (Bundle.clip a ⊥ k - Bundle.clip a ⊥ l)
   have q46 := Cash.Proof.normSub q3 _ _ _ _ q29 (Cash.Proof.normNeg q45 _ _ q41 q44) (@Cash.Proof.both _ _ q24 _ _ _ _ _ _ q42 (@Cash.Proof.left1 _ _ q26 q11 _ _ _ (@Cash.Proof.ajs _ _ q11 _) (@Cash.Proof.aj _ _ q26 _))
     (@Cash.Proof.azl _ _ _))
   have q47 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q46 q14
   have q49 := @Cash.Proof.cLeaf (Scale.R G) q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R G) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q52 := @Cash.Proof.both (Scale.R G) _ q26 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q42 q52 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q54 := Cash.Proof.normSub q45 _ _ _ _ q41 (Cash.Proof.normNeg q3 _ _ q29 q53) (@Cash.Proof.both _ _ q24 _ _ _ _ _ _ q42 (@Cash.Proof.right1 _ _ _ q51 _ _ _ (@Cash.Proof.aj _ _ _ q51) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.azl _ _ _))
   have q55 := fun (q48 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q54 q48
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (@le_reclip _ _ _ κH H _ W X X' a qi1 _ _ h U V)
   have q58 := @Cash.Proof.cLeaf (Scale.R G) q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q50 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q49 q59 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q62 := fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q26 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q11))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q56 q57 q60)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q26 _ (@Cash.Proof.normAtom (Scale.R G) q5 (mark a V)) (Cash.Proof.normNeg _ _ _ q18 q20)
     (@Cash.Proof.ajs _ _ _ q26)) (@Cash.Proof.normNeg _ _ _ _ _ q30 q43) (@Cash.Proof.left1 _ _ q26 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q26 _))) (clip hv)
   have q65 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) Cash.Proof.z q51 q43 (@Cash.Proof.azl (Scale.R G) q5 q51)
   have q66 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q51
   have q67 := @Cash.Proof.azl (Scale.R G) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q51)
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q20 (Cash.Proof.right1 _ _ _ _ _ q65 q66) q67
   have q70 := fun (q1 : ¬q2 = q3) => have q63 := (Or.resolve_left (Or.imp q47 q55 (Cash.Proof.neCases _ _ _ q1)) q62 :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.hadd _ _ _ _ _ q63 q64 q68)
     (@Cash.Proof.both _ _ _ q11 _ q51 _ _ _ (@Cash.Proof.cLeaf _ _ q7 _ _ rfl) q50 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q69 :)
   exact Classical.byContradiction q70)

variable [W.Graded]

theorem grade_reclip (h : k.rate ≤ l.rate) (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    a.d U k + b.d V k ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k + a.pole b f l := by
  obtain ⟨U',hu⟩ := a.best U k
  obtain ⟨V',hv⟩ := b.best V k
  have e : a.d U k + b.d V k - (a.d (f.stop U V) k + b.d (f.pass U V) k) ≤
      a.d U' l + b.d V' l - (a.d (f.stop U' V') l + b.d (f.pass U' V') l) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q4 := @le_reclip _ _ _ κH H _ W X X' a qi1 _ _ h (Hom.stop f U V) (Hom.stop f U' V')
     have q6 := @Best.reclip _ _ _ _ _ _ _ _ _ qi1 _ _ _ _ _ hu h
     have q8 := @Best.reclip _ _ _ _ _ _ _ _ _ qi1 _ _ _ _ _ hv h
     have q11 := @le_reclip _ _ _ κH H _ W Y Y' b qi1 _ _ h (Hom.pass f U V) (Hom.pass f U' V')
     have q14 := fun (q1 : ¬d a U k + d b V k - (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k) ≤ d a U' l + d b V' l - (d a (Hom.stop f U' V') l + d b (Hom.pass f U' V') l)) =>
       have q2 : (0 : (Scale.R G)) ≤ k.rate := ((@Roof.Speed.nonneg G t k) :);
       have q3 : ((Sub.delta (Hom.stop f U V) (Hom.stop f U' V') + Sub.delta (Hom.pass f U V) (Hom.pass f U' V')) : (Scale.R G)) ≤ (Sub.delta U U' + Sub.delta V V') := ((@Hom.delta_stop_pass G κC C X Y f U U' V V') :);
       have q5 : ((d a (Hom.stop f U' V') l - k.rate * Sub.delta (Hom.stop f U V) (Hom.stop f U' V')) : (Scale.R G)) ≤ (d a (Hom.stop f U V) k + bump a k l) := (q4 :);
       have q7 : ((d a U k + bump a k l) : (Scale.R G)) = (d a U' l - k.rate * Sub.delta U U') := (q6 :); have q9 : ((d b V k + bump b k l) : (Scale.R G)) = (d b V' l - k.rate * Sub.delta V V') := (q8 :);
       have q10 : ((d a U' l + d b V' l - (d a (Hom.stop f U' V') l + d b (Hom.pass f U' V') l)) : (Scale.R G)) < (d a U k + d b V k - (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) := ((not_le.mp q1) :);
       have q12 : ((d b (Hom.pass f U' V') l - k.rate * Sub.delta (Hom.pass f U V) (Hom.pass f U' V')) : (Scale.R G)) ≤ (d b (Hom.pass f U V) k + bump b k l) := (q11 :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q2) (sub_nonneg.mpr q3)) + q5 + q7 + q9 + q10 + q12 : (0 : (Scale.R G)) < 0) :)
     exact Classical.byContradiction q14)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a (Hom.stop f U V) k) + Scale.R.val (d b (Hom.pass f U V) k) + Scale.R.val (pole a b f l)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val (d a U k) + Scale.R.val (d b V k) - q2
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 : (Tropic.Basis q5) := { base := 37, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a
                                     (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))) 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q7) fun h => q8)) (Tropic.fork q5 5
                                     (Tropic.fork q5 4 (fun h => Scale.R.val (d a (Hom.stop f U V) k) + Scale.R.val (d b (Hom.pass f U V) k)) fun h => Scale.R.val (pole a b f l)) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                     q6) fun h => Scale.R.val (d a U k) + Scale.R.val (d b V k))))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q7 q6) fun h => Tropic.Step.zero q5) (Tropic.fork q5 11
     (fun h => Scale.R.val (d a U k + d b V k) - Scale.R.val (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) (Tropic.fork q5 12 (fun h => Scale.R.val (d a U' l + d b V' l) - Scale.R.val (d a (Hom.stop f U' V') l + d b
     (Hom.pass f U' V') l)) fun h => Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l)))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Scale.R.val (d a U' l) + Scale.R.val (d b V' l)) fun h =>
     Tropic.Op.sub q5 (Scale.R.val (d a U k + d b V k) - Scale.R.val (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) (Scale.R.val (d a U' l + d b V' l) - Scale.R.val (d a (Hom.stop f U' V') l + d b (Hom.pass f U' V') l)))
     (Tropic.fork q5 16 (fun h => Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l)) (Tropic.fork q5 17 (fun h => Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a
     (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))) fun h => Tropic.Op.sub q5 (max (Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b
     (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))) 0) (Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))))))) }
   have q10 := Tropic.spot_intro q5 q9 4 (Scale.R.val (d a (Hom.stop f U V) k) + Scale.R.val (d b (Hom.pass f U V) k)) 37 rfl rfl
   have q11 := Tropic.spot_intro q5 q9 5 (Scale.R.val (pole a b f l)) 37 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ (Tropic.spot_intro q5 q9 6 q2 37 rfl rfl) (@Eq.refl (Hy ℝ) q2)
   have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q9 q6 _ (@Tropic.spot_intro q5 q9 7 q6 37 rfl rfl) q2 _ (Tropic.spot_intro q5 q9 6 q2 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 8 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ q2))
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 3 q8 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 37 rfl rfl) q7 _ (@Tropic.spot_intro q5 q9 2 q7 37 rfl rfl)
     (@Tropic.Op.subRow q5 q7 _))) _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 11 _ 37 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q5 q9 8 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 9 _ 37 rfl rfl) q6 _ (@Tropic.spot_intro q5 q9 7 q6 37 rfl rfl) q7 _ (@Tropic.spot_intro q5 q9 2 q7 37 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 14 _ 37 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 11 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 14 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 0 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 13 _ 37 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q5 q9 16 _ 37 rfl rfl) rfl) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q21 := Tropic.spot_intro q5 q9 10 (Tropic.Step.zero q5) 37 rfl rfl
   have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   let q25 := Tropic.Step.two q5
   have q26 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 3 q8 37 rfl rfl) _ _ q21 q7 _ (Tropic.spot_intro q5 q9 2 q7 37 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q41 := Tropic.spot_intro q5 q9 15 (Tropic.Op.sub q5 (Scale.R.val (d a U k + d b V k) - Scale.R.val (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) (Scale.R.val (d a U' l + d b V' l) - Scale.R.val (d a (Hom.stop f U' V') l + d b
     (Hom.pass f U' V') l))) 37 rfl rfl
   have q42 := @Iff.mp (Scale.R.val (d a U k + d b V k - (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) ≤ Scale.R.val (d a U' l + d b V' l - (d a (Hom.stop f U' V') l + d b (Hom.pass f U' V') l))) (Tropic.Good q5 true true
     (Tropic.Op.sub q5 (Scale.R.val (d a U k + d b V k) - Scale.R.val (d a (Hom.stop f U V) k + d b (Hom.pass f U V) k)) (Scale.R.val (d a U' l + d b V' l) - Scale.R.val (d a (Hom.stop f U' V') l + d b (Hom.pass f U' V') l))))
     (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) e)
   have q44 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 18 _ 37 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q55 := Tropic.spot_intro q5 q9 1 (Tropic.Step.one q5) 37 rfl rfl
   have q58 := Tropic.spot_intro q5 q9 0 (max (Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))) 0) 37 rfl rfl
   have q59 := @grade _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f U' V' l
   have q60 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (max (Scale.R.val (d a U' l) + Scale.R.val (d b V' l) - (Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val
     (pole a b f l))) 0)) (@Iff.refl _) q59
   have q61 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have q63 := fun (q1 : ¬AlmostLE (Scale.v t.h) (Scale.R.val (d a U k) + Scale.R.val (d b V k)) q2) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
     have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@grade G κC C κH H t W X Y X' Y' a b qi1 qi2 f U' V' l))) :); have q33 := (fun
     (q24 : ¬Tropic.Cmp q5 q25 q7 q8) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 3 q8 37 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 37 3)) q27 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q5 q9 2 q7 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q28) 0 (@Tropic.checked q5 q9 _ 37 rfl rfl) q31 :) :); have q36 := (fun (q23 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) =>
     have q34 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q23 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q34 :) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :);
     have q38 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 9 _ 37 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q21 q22) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 9))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) _ q39 :); have q50 := (fun (q47 : Tropic.Good q5 true true q8) => have q48 := (Tropic.Step.sign_zero _ q8
     (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q48 :) :); have q52 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (Scale.R.val (d a U' l) + Scale.R.val
     (d b V' l) - (Scale.R.val (d a (Hom.stop f U' V') l) + Scale.R.val (d b (Hom.pass f U' V') l) + Scale.R.val (pole a b f l))) 0)) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q9 0 _ 37 rfl rfl) q3 :);
     have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q43 (Tropic.Pack.spot (Nat.pow 37 18)) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
     (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q41 q42) _ q45 :); (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 37 3)) (@Tropic.spot_intro q5 _ 3 q8 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
     (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 0))) (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q46) 0 (@Tropic.checked q5 q9 _ 37 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :);
     have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q5 q9 2 q7 37 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q5 _ _ _
     (@Iff.mp _ _ (@Iff.refl _) (@grade G κC C κH H t W X Y X' Y' a b qi1 qi2 f U' V' l))) (Tropic.Mag.rootMark q5 (Scale.v t.h)) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q25 q7 _
     (Tropic.spot_intro q5 q9 2 q7 37 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 37 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q25 q8 _ (Tropic.spot_intro q5 q9 3 q8 37 rfl rfl) _ _
     (@Tropic.spot_intro q5 q9 0 _ 37 rfl rfl) q53 q54 (@Tropic.Mag.twoMark q5 _))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q55 q60 (Tropic.Step.cmp_link _ q25 _ _ q53 q54) _ q57 q61 :); (Tropic.Mag.finish _ _ q62 :)
   exact Classical.byContradiction q63)

theorem pole_mono (h : k.rate ≤ l.rate) (f : X ⟶ₕ Y) :
    a.pole b f k ≤ₐ[t.h.v] a.pole b f l := by
  have e := a.grade_reclip (a ×ᵥ b) h ((Hom.id X).pair f) ⊤ ⊥
  have ker : ((Hom.id X).pair f).ker = ⊥ := by ext; simp [El.ext_iff]; simp +contextual
  rw [Hom.pass_bot, ← Hom.graphOver_eq_image, Hom.graphOver_top] at e
  simp [ker] at e
  change a.vol k - (a ×ᵥ b).d f.graph k ≤ₐ[t.h.v] _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (vol a k) - Scale.R.val (d (prod a b) f.graph k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - Scale.R.val (pole a b f l)
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   have q9 := Tropic.Op.subRow q5 (Scale.R.val (vol a k)) (Scale.R.val (d (prod a b) f.graph k))
   let q10 := Scale.R.val (pole a (prod a b) (Hom.pair (Hom.id X) f) l)
   let q11 : (Tropic.Basis q5) := { base := 41, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (pole a a (Hom.id X) l) - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q7)
                                      (Tropic.fork q5 3 (fun h => q8) fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (d (prod a b) f.graph k)) fun h => Scale.R.val (vol a k)) (Tropic.fork q5 7 (fun h => q6)
                                      (Tropic.fork q5 8 (fun h => Scale.R.val (pole a b f l)) fun h => Tropic.Op.sub q5 q7 q6)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.zero q5) fun h => q10)
     (Tropic.fork q5 12 (fun h => Scale.R.val (d (prod a b) f.graph k) + q10) (Tropic.fork q5 13 (fun h => Scale.R.val (vol a k) - (Scale.R.val (d (prod a b) f.graph k) + q10)) fun h => Tropic.Op.sub q5 (max (Scale.R.val
     (vol a k) - (Scale.R.val (d (prod a b) f.graph k) + q10)) 0) (Scale.R.val (vol a k) - (Scale.R.val (d (prod a b) f.graph k) + q10))))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => max (Scale.R.val (vol a k) - (Scale.R.val (d
     (prod a b) f.graph k) + q10)) 0) (Tropic.fork q5 16 (fun h => Scale.R.val (pole a a (Hom.id X) l)) fun h => Scale.R.val (pole a a (Hom.id X) l) + Scale.R.val (pole a b f l))) (Tropic.fork q5 18 (fun h => q10 - (Scale.R.val (pole a a
     (Hom.id X) l) + Scale.R.val (pole a b f l))) (Tropic.fork q5 19 (fun h => Tropic.Op.sub q5 (max (q10 - (Scale.R.val (pole a a (Hom.id X) l) + Scale.R.val (pole a b f l))) 0) (q10 - (Scale.R.val (pole a a (Hom.id X) l) + Scale.R.val
     (pole a b f l)))) fun h => max (q10 - (Scale.R.val (pole a a (Hom.id X) l) + Scale.R.val (pole a b f l))) 0)))) }
   have q12 := Tropic.spot_intro q5 q11 5 (Scale.R.val (d (prod a b) f.graph k)) 41 rfl rfl
   have q13 := Tropic.spot_intro q5 q11 6 (Scale.R.val (vol a k)) 41 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 4 q2 41 rfl rfl) _ _ q12 _ _ q13 q9
   have q15 := Tropic.spot_intro q5 q11 8 (Scale.R.val (pole a b f l)) 41 rfl rfl
   have q16 := Tropic.Op.subRow q5 q2 (Scale.R.val (pole a b f l))
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 7 q6 41 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q11 4 q2 41 rfl rfl) q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 41 rfl rfl) q7 _ (@Tropic.spot_intro q5 q11 2 q7 41 rfl rfl)
     (@Tropic.Op.subRow q5 q7 _))) _ (@Tropic.Lin.radd q5 q11 _ _ q12 q10 _ (@Tropic.spot_intro q5 q11 11 q10 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 41 rfl rfl) rfl)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 9 _ 41 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 7 q6 41 rfl rfl) q7 _ (@Tropic.spot_intro q5 q11 2 q7 41 rfl rfl)
     (@Tropic.Op.subRow q5 q7 q6)) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 16 _ 41 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q11 17 _ 41 rfl rfl) rfl)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 41 rfl rfl) _ _ q13 (@Tropic.Op.subRow q5 _ _)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 0 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 16 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 17 _ 41 rfl rfl) q10 _ (@Tropic.spot_intro q5 q11 11 q10 41 rfl rfl)
     (@Tropic.Op.subRow q5 q10 _)) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
   let q28 := Tropic.Step.two q5
   have q29 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 41 rfl rfl) q7 _
     (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q30 := Tropic.spot_intro q5 q11 10 (Tropic.Step.zero q5) 41 rfl rfl
   have q44 := Tropic.spot_intro q5 q11 1 (Tropic.Step.one q5) 41 rfl rfl
   have q57 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q59 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q11 19 _ 41 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q72 := Tropic.spot_intro q5 q11 0 (Scale.R.val (pole a a (Hom.id X) l) - 0) 41 rfl rfl
   have q73 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (Scale.R.val (pole a a (Hom.id X) l) - 0)) (@Iff.refl _) (@pole_id _ _ _ _ _ _ _ X X' a qi1 qi2 l)
   have q74 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))))) 41 rfl rfl
   have q76 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 (Scale.R.val (pole a b f l))) => have q34 := (fun (q33 : ¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :);
     have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi1 qi2 l))) :); have q37 := (fun (q27 : ¬Tropic.Cmp q5 q28 q7 q8) =>
     have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q30 rfl)
     (Tropic.Pack.spot (Nat.pow 41 3)) q31 :); (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 3))))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q5 q11 _ 41 rfl rfl) q35 :) :); have q40 := (fun (q26 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q38 := (Tropic.Op.maxComp q5 q6
     (Tropic.Step.zero q5) q26 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (@Tropic.spot_intro q5 q11 9 _ 41 rfl rfl) q41 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) (Classical.byContradiction q34) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _)
     (@pole_id G κC C κH H t W X X' a qi1 qi2 l))) (Tropic.Mag.rootMark q5 (Scale.v t.h)) :); have q48 := (fun (q43 : Tropic.Promo q5 true q8 (max (Scale.R.val (vol a k) - (Scale.R.val (d (prod a b) f.graph k) + q10)) 0)) =>
     have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q28 q7 _ (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) (Classical.byContradiction q37) q35
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q28 q8 _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q43) (@Tropic.Step.cmp_link q5 q28 q7 q8
     (Classical.byContradiction q37) q35) (@Tropic.Mag.twoMark q5 _))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) _ _ q44 (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q5 q28 q8 _
     (@Tropic.Step.promo_cmp q5 q8 _ _ q43) (@Tropic.Step.cmp_link q5 q28 q7 q8 (Classical.byContradiction q37) q35)) _ q46 (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
     have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) q42 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 15))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q25) _ q50 :); have q55 := (fun (q52 : Tropic.Promo q5 true q8 (max (q10 - (Scale.R.val (pole a a (Hom.id X) l) + Scale.R.val
     (pole a b f l))) 0)) => have q53 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q28 q7 _ (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl)
     (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q28 q8 _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q52)
     (@Tropic.Step.cmp_link q5 q28 q7 q8 (Classical.byContradiction q37) q35) (@Tropic.Mag.twoMark q5 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl) _ _ q44 (@Iff.mp _ _ (@Iff.refl _)
     (@pole_pair G κC C κH H t W X X Y X' X' Y' a a b qi1 qi2 _ f l)) (@Tropic.Step.cmp_link q5 q28 q8 _ (@Tropic.Step.promo_cmp q5 q8 _ _ q52) (@Tropic.Step.cmp_link q5 q28 q7 q8 (Classical.byContradiction q37) q35)) _ q53
     (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 14)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))) q56 :); have q66 := (fun (q63 : Tropic.Good q5 true true q8) => have q64 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q63 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q64 :) :); have q68 := (fun (q3 : ¬Tropic.Promo q5 true q8 (Scale.R.val (pole a a (Hom.id X) l) - 0)) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q5 q11 0 _ 41 rfl rfl) q3 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 19)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q51 _
     (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) :); (Tropic.Lin.finish q5 q11 true q8 true (Tropic.Pack.spot (Nat.pow 41 3)) (@Tropic.spot_intro q5 _ 3 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9))
     (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16))
     (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))))) q62 0 (@Tropic.checked q5 q11 _ 41 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) q35 :); have q71 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q28 q7 _ (Tropic.spot_intro q5 q11 2 q7 41 rfl rfl) q8 _
     (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q28 q8 _ (Tropic.spot_intro q5 q11 3 q8 41 rfl rfl) _ _
     (@Tropic.spot_intro q5 q11 0 _ 41 rfl rfl) q69 q70 (@Tropic.Mag.twoMark q5 _))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q44 q73 (Tropic.Step.cmp_link _ q28 _ _ q69 q70) _ q71 q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
