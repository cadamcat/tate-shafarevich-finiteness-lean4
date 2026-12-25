-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA Obj

set_option synthInstance.maxSize 4096
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

namespace Sizes


end Sizes

open scoped Sizes

namespace Obj.Sub

/-- Symmetric distance. -/
def delta (U V : X.Sub) : G.R := U.leak V + V.leak U

theorem legal_delta : Legal (@delta G _ C) := by unfold delta; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app (Plot.app
                                                   (legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))

variable (U V W : X.Sub)

theorem delta_comm : U.delta V = V.delta U := add_comm ..

theorem delta_nonneg : 0 ≤ U.delta V := by (set_option backward.isDefEq.respectTransparency false in
                                            have q6 := fun (q1 : ¬0 ≤ delta U V) => have q2 : (0 : (Scale.R G)) ≤ (leak U V) := ((@leak_nonneg G κC C X U V) :); have q3 : ((leak U V + leak V U) : (Scale.R G)) < 0 := ((not_le.mp q1) :);
                                              have q4 : (0 : (Scale.R G)) ≤ (leak V U) := ((@leak_nonneg G κC C X V U) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : (Scale.R G)) < 0) :)
                                            exact Classical.byContradiction q6)

@[simp] theorem delta_self : U.delta U = 0 := by simp [delta]
@[simp] theorem delta_bot : U.delta ⊥ = U.dim := by simp [delta]
@[simp] theorem bot_delta : (⊥ : X.Sub).delta U = U.dim := by simp [delta]

theorem leak_le_delta : U.leak V ≤ U.delta V := by (set_option backward.isDefEq.respectTransparency false in
                                                    have q5 := fun (q1 : ¬leak U V ≤ delta U V) => have q2 : (0 : (Scale.R G)) ≤ (leak V U) := ((@leak_nonneg G κC C X V U) :);
                                                      have q3 : ((leak U V + leak V U) : (Scale.R G)) < (leak U V) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : (Scale.R G)) < 0) :)
                                                    exact Classical.byContradiction q5)

theorem delta_eq : U.delta V = (U ⊔ V).dim - (U ⊓ V).dim := by
  rw [delta, leak_eq, leak, inf_comm V]
  abel

theorem delta_le_dim : U.delta V ≤ X.dim := by rw [delta_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                               have q6 := fun (q1 : ¬dim (U ⊔ V) - dim (U ⊓ V) ≤ Obj.dim X) => have q2 : (0 : (Scale.R G)) ≤ (dim (U ⊓ V)) := ((@dim_nonneg G κC C X (U ⊓ V)) :);
                                                                 have q3 : ((dim (U ⊔ V)) : (Scale.R G)) ≤ (Obj.dim X) := ((@dim_le G κC C X (U ⊔ V)) :);
                                                                 have q4 : ((Obj.dim X) : (Scale.R G)) < (dim (U ⊔ V) - dim (U ⊓ V)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : (Scale.R G)) < 0) :)
                                                               exact Classical.byContradiction q6)

theorem delta_triangle : U.delta W ≤ U.delta V + V.delta W := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   let q4 := Cash.Proof.pre (leak U W) (nat_lit 1) Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak U W)) q5
   let q7 := Cash.Proof.pre (leak U V) (nat_lit 1) Cash.Proof.eps
   let q8 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
   let q9 := Cash.Proof.pre (leak V W) (nat_lit 1) Cash.Proof.eps
   let q10 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
   have q11 := @Cash.Proof.normAdd _ q3 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak U V)) (@Cash.Proof.normAtom (Scale.R G) q3 (leak V W)) (@Cash.Proof.ajs (Scale.R G) q3 q8 q10)
   have q12 := @Cash.Proof.aj (Scale.R G) q3 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q13 := @Cash.Proof.aj (Scale.R G) q3 q10 (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4))
   have q14 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q11 q6 (@Cash.Proof.left1 _ q3 _ _ _ _ _ q12 q13)
   have q15 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q14 (@leak_triangle G κC C X U V W)
   let q16 := Cash.Proof.pre (leak V U) (nat_lit 1) Cash.Proof.eps
   let q17 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q16
   have q18 := @Cash.Proof.normAdd _ q3 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak U V)) (@Cash.Proof.normAtom (Scale.R G) q3 (leak V U)) (@Cash.Proof.ajs (Scale.R G) q3 q8 q17)
   let q19 := Cash.Proof.pre (leak W V) (nat_lit 1) Cash.Proof.eps
   let q20 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q19
   have q21 := @Cash.Proof.normAdd _ q3 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak V W)) (@Cash.Proof.normAtom (Scale.R G) q3 (leak W V)) (@Cash.Proof.aj (Scale.R G) q3 q10 q20)
   have q22 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q10 q17) (Cash.Proof.node q8 q20)
   have q23 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q17 q10) (@Cash.Proof.aj (Scale.R G) q3 q8 q20) q22
   have q24 := @Cash.Proof.cLeaf (Scale.R G) q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @Cash.Proof.cLeaf (Scale.R G) q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q27 := @Cash.Proof.cLeaf (Scale.R G) q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf (Scale.R G) q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q30 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q26 q29 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q31 := @Cash.Proof.normNeg _ q3 (delta U V + (leak V W + leak W V)) _ _ (@Cash.Proof.normAdd _ q3 _ _ _ _ _ q18 q21 q23) q30
   let q32 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q4
   let q33 := Cash.Proof.pre (leak W U) (nat_lit 1) Cash.Proof.eps
   let q34 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q33
   have q35 := @Cash.Proof.normAdd _ q3 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak U W)) (@Cash.Proof.normAtom (Scale.R G) q3 (leak W U)) (@Cash.Proof.ajs (Scale.R G) q3 q32 q34)
   have q36 := @Cash.Proof.aj (Scale.R G) q3 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   let q37 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9
   let q38 := Cash.Proof.node q34 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q16)
   have q39 := @Cash.Proof.right1 _ q3 _ _ _ _ _ q36 (@Cash.Proof.aj (Scale.R G) q3 q37 q38)
   have q40 := @Cash.Proof.ajs (Scale.R G) q3 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
   let q41 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
   let q42 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19) q32
   have q43 := @Cash.Proof.right1 _ q3 _ _ _ _ _ q40 (@Cash.Proof.aj (Scale.R G) q3 q41 q42)
   have q44 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q37 q38) (Cash.Proof.node q41 q42)
   have q45 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q35 q31 (@Cash.Proof.both _ q3 _ _ _ _ _ _ _ q39 q43 q44)
   have q47 := @Cash.Proof.cLeaf (Scale.R G) q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak W U)) q47
   have q49 := @Cash.Proof.normAdd _ q3 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (leak W V)) (@Cash.Proof.normAtom (Scale.R G) q3 (leak V U)) (@Cash.Proof.ajs (Scale.R G) q3 q20 q17)
   have q50 := @Cash.Proof.ajs (Scale.R G) q3 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
   have q51 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q17) q20
   have q52 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q49 q48 (@Cash.Proof.left0 _ q3 _ _ _ _ _ q50 q51)
   have q53 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q52 (@leak_triangle G κC C X W V U)
   have q54 := @Cash.Proof.cLeaf (Scale.R G) q3 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q47 q54 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q56 := @Cash.Proof.left1 _ q3 _ _ _ _ _ q55 (@Cash.Proof.azr (Scale.R G) q3 q37)
   have q57 := @Cash.Proof.cLeaf (Scale.R G) q3 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.left0 _ q3 _ _ _ _ _ q57 (@Cash.Proof.azl (Scale.R G) q3 q32)
   have q59 := @Cash.Proof.left1 _ q3 _ _ _ _ _ q58 (@Cash.Proof.aj (Scale.R G) q3 q41 q32)
   have q60 := @Cash.Proof.aj (Scale.R G) q3 q37 (Cash.Proof.node q41 q32)
   have q62 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q27 q62 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q64 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q24 q63 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q66 := fun (q1 : ¬delta U W ≤ delta U V + delta V W) => have q46 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q45 (Cash.Proof.negLE _ _ _ q1) :); have q61 := (@Cash.Proof.hadd _ q3 _ _ _ _ _ q46 q53
     (@Cash.Proof.both _ q3 _ _ _ _ _ _ _ q56 q59 q60) :); have q65 := (@Cash.Proof.hadd _ q3 _ Cash.Proof.Kind.gt _ _ _ q15 q61 q64 :); (@Cash.Proof.hfalse _ q3 q65 :)
   exact Classical.byContradiction q66)

@[simp] theorem delta_eq_zero : U.delta V = 0 ↔ U = V := by
  rw [delta, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),
    leak_eq_zero, leak_eq_zero]
  exact le_antisymm_iff.symm

end Obj.Sub

namespace Sizes


end Sizes

namespace Hom
variable (f : X ⟶ₕ Y) (U U' : X.Sub) (V V' : Y.Sub)

/-- Kernel-side cut. -/
def stop (U : X.Sub) (V : Y.Sub) : X.Sub := U ⊓ f.preimage V
/-- Image-side cut. -/
def pass (U : X.Sub) (V : Y.Sub) : Y.Sub := f.image U ⊔ V

theorem legal_stop : Legal (@stop G _ C) := by unfold stop; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                 (Plot.app (Sub.legal_inf J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                 (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_preimage J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›)
theorem legal_pass : Legal (@pass G _ C) := by unfold pass; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                 (Plot.app (Sub.legal_sup J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                 (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
                                                 (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                 (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                 (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›

theorem dim_stop_pass : (f.stop U V).dim + (f.pass U V).dim = U.dim + V.dim := by
  have e := f.leak_image U V
  rw [Sub.leak_eq, Sub.leak] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Sub.dim (stop f U V) + Sub.dim (pass f U V)
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (image f U ⊔ V))
   let q6 := Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf (Scale.R G) q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) q7
   have q9 := Cash.Proof.normSub _ _ _ _ _ q5 q8 (@Cash.Proof.aj _ _ _ _)
   let q10 := Cash.Proof.pre (Sub.dim (image f U ⊔ V)) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R G) q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := @Cash.Proof.cLeaf (Scale.R G) q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q14 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (U ⊓ preimage f V))
   let q15 := Cash.Proof.pre (Sub.dim (U ⊓ preimage f V)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q17 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (Cash.Proof.normNeg _ _ _ q14 q16) (@Cash.Proof.aj (Scale.R G) q4 q18 q19)
   have q21 := @Cash.Proof.aj (Scale.R G) q4 q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q23 := Cash.Proof.node q18 q22
   let q24 := Cash.Proof.node q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q18 q22) q21 (@Cash.Proof.aj (Scale.R G) q4 q23 q24)
   have q26 := Cash.Proof.normSub _ _ _ _ _ q20 (@Cash.Proof.normNeg _ q4 _ _ _ q9 q13) q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 e
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q18 _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) (@Cash.Proof.aj _ _ q18 _)) (@Cash.Proof.normNeg _ _ q2 _ _
     (@Cash.Proof.normAdd _ _ _ _ _ _ _ q14 q5 (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ _ _ q22 q19 _ _ _ q11 q16 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) (@Cash.Proof.both _ _ q18 _ q22 q19 q23 q24 _ (@Cash.Proof.aj
     (Scale.R G) q4 q18 q22) (@Cash.Proof.ajs _ _ _ q19) (@Cash.Proof.aj (Scale.R G) q4 q23 q24))
   have q30 := fun (q28 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Sub.dim U + Sub.dim V)) => Cash.Proof.certify _ _ _ _ q29 q28
   have q32 := Cash.Proof.normAdd _ _ _ _ _ q14 q5 (@Cash.Proof.ajs _ _ _ _)
   have q33 := @Cash.Proof.cLeaf (Scale.R G) q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q7 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ q18 _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) (@Cash.Proof.aj _ _ q18 _)) q34
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q37 := @Cash.Proof.ajs (Scale.R G) q4 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q39 := @Cash.Proof.aj (Scale.R G) q4 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q40 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q36) (Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))
   have q41 := Cash.Proof.normSub q2 _ _ _ _ q32 q35 (Cash.Proof.both _ _ _ _ _ _ _ q37 q39 q40)
   have q42 := fun (q31 : Cash.Proof.cmp Cash.Proof.Kind.gt (Sub.dim U + Sub.dim V) q2) => Cash.Proof.certify _ _ _ _ q41 q31
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q17) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q10) rfl
   have q46 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q36
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q15) (@Eq.refl Bool true)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q6) rfl
   have q49 := @Cash.Proof.mulL (Scale.R G) _ q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) q47 q48 q39
   have q50 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) q49 q40
   have q52 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q23 q24)) => have q51 := (Cash.Proof.hadd _ _ _ _ _ q43 (Cash.Proof.heqMul _ _ _ q27 q50) (@Cash.Proof.both _ _ q23 q24 _ _ _ _ _
     (@Cash.Proof.both _ _ q18 q22 _ q36 _ _ _ q33 (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.both _ _ q19 _ q38 _ _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _
     (@Eq.refl Bool true)) q7 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
   have q55 := fun (q1 : ¬q2 = Sub.dim U + Sub.dim V) => have q53 := (Or.resolve_left (Or.imp q30 q42 (Cash.Proof.neCases _ _ _ q1)) q52 :); have q54 := (Cash.Proof.hadd _ _ _ _ _ q27 q53 (@Cash.Proof.both _ _ q23 q24 _ _ _ _ _
     (@Cash.Proof.both _ _ q18 q22 _ q36 _ _ _ q33 (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.both _ _ q19 _ q38 _ _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _
     (@Eq.refl Bool true)) q7 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
   exact Classical.byContradiction q55)

theorem stop_mono {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.stop U V ≤ f.stop U' V' :=
  inf_le_inf h (f.preimage_mono k)

theorem pass_mono {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.pass U V ≤ f.pass U' V' :=
  sup_le_sup (f.image_mono h) k

theorem leak_stop_pass :
    (f.stop U V).leak (f.stop U' V') + (f.pass U V).leak (f.pass U' V') ≤
      U.leak U' + V.leak V' := by
  have h : f.stop (U ⊓ U') (V ⊓ V') ≤ f.stop U V ⊓ f.stop U' V' :=
    le_inf (f.stop_mono inf_le_left inf_le_left) (f.stop_mono inf_le_right inf_le_right)
  have k : f.pass (U ⊓ U') (V ⊓ V') ≤ f.pass U V ⊓ f.pass U' V' :=
    le_inf (f.pass_mono inf_le_left inf_le_left) (f.pass_mono inf_le_right inf_le_right)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := stop f U V
   let q3 := pass f U V
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   let q6 := U ⊓ U'
   let q7 := V ⊓ V'
   let q8 := Cash.Proof.pre (Sub.dim q6) (nat_lit 1) Cash.Proof.eps
   let q9 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8
   let q10 := Cash.Proof.pre (Sub.dim q7) (nat_lit 1) Cash.Proof.eps
   let q11 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
   have q12 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q6)) (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q7)) (@Cash.Proof.aj (Scale.R G) q5 q9 q11)
   have q13 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim (stop f q6 q7))
   have q14 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim (pass f q6 q7))
   let q15 := Cash.Proof.pre (Sub.dim (stop f q6 q7)) (nat_lit 1) Cash.Proof.eps
   let q16 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
   let q17 := Cash.Proof.pre (Sub.dim (pass f q6 q7)) (nat_lit 1) Cash.Proof.eps
   let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
   have q19 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q13 q14 (@Cash.Proof.ajs (Scale.R G) q5 q16 q18)
   have q20 := @Cash.Proof.cLeaf (Scale.R G) q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := @Cash.Proof.cLeaf (Scale.R G) q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q22 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q17
   let q23 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q15
   have q24 := @Cash.Proof.both (Scale.R G) q5 q18 q16 q22 q23 Cash.Proof.z Cash.Proof.z Cash.Proof.z q20 q21 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   let q25 := Cash.Proof.node q22 q9
   have q26 := @Cash.Proof.aj (Scale.R G) q5 q25 (Cash.Proof.node q23 q11)
   have q27 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q9 q22) (@Cash.Proof.ajs (Scale.R G) q5 q11 q23) q26
   have q28 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q12 (@Cash.Proof.normNeg _ q5 _ _ _ q19 q24) q27
   have q29 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ q28 (@dim_stop_pass G κC C X Y f q6 q7)
   have q30 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q17) (@Eq.refl Bool true)
   have q31 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q8) rfl
   let q32 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
   have q33 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj (Scale.R G) q5 q18 q32)
   have q34 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q15) (@Eq.refl Bool true)
   have q35 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q10) rfl
   let q36 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10
   have q37 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj (Scale.R G) q5 q16 q36)
   have q38 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q18 q32) (Cash.Proof.node q16 q36)
   have q39 := @Cash.Proof.heqMul _ q5 _ _ _ q29 (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q33 q37 q38)
   let q40 := Cash.Proof.pre (Sub.dim U) (nat_lit 1) Cash.Proof.eps
   let q41 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q40
   let q42 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Sub.dim V) (nat_lit 1) Cash.Proof.eps)
   have q43 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim V)) (@Cash.Proof.ajs (Scale.R G) q5 q41 q42)
   let q44 := Cash.Proof.pre (Sub.dim q2) (nat_lit 1) Cash.Proof.eps
   let q45 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q44
   let q46 := Cash.Proof.pre (Sub.dim q3) (nat_lit 1) Cash.Proof.eps
   let q47 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q46
   have q48 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q2)) (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q3)) (@Cash.Proof.ajs (Scale.R G) q5 q45 q47)
   have q49 := @Cash.Proof.cLeaf (Scale.R G) q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R G) q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   let q52 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q44
   let q53 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q46
   let q54 := Cash.Proof.node q41 q52
   have q55 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q41 q52) (@Cash.Proof.aj (Scale.R G) q5 q53 q54)
   have q56 := @Cash.Proof.aj (Scale.R G) q5 q42 (Cash.Proof.node q53 q54)
   have q57 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q43 (@Cash.Proof.normNeg _ q5 _ _ _ q48 q51) (@Cash.Proof.left1 _ q5 _ _ _ _ _ q55 q56)
   have q58 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ q57 (@dim_stop_pass G κC C X Y f U V)
   have q59 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim (q2 ⊓ stop f U' V'))
   let q60 := Cash.Proof.pre (Sub.dim (q2 ⊓ stop f U' V')) (nat_lit 1) Cash.Proof.eps
   have q61 := @Cash.Proof.cLeaf (Scale.R G) q5 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q62 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q60
   have q63 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q2)) (@Cash.Proof.normNeg _ q5 _ _ _ q59 q61) (@Cash.Proof.ajs (Scale.R G) q5 q45 q62)
   let q64 := Sub.dim (q3 ⊓ pass f U' V')
   let q65 := Cash.Proof.pre q64 (nat_lit 1) Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf (Scale.R G) q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q64) q66
   let q68 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q65
   have q69 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q3)) q67 (@Cash.Proof.ajs (Scale.R G) q5 q47 q68)
   let q70 := Cash.Proof.node q47 q45
   have q71 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q45 q47) (@Cash.Proof.aj (Scale.R G) q5 q68 q70)
   have q72 := @Cash.Proof.aj (Scale.R G) q5 q62 (Cash.Proof.node q68 q70)
   have q73 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q63 q69 (@Cash.Proof.left1 _ q5 _ _ _ _ _ q71 q72)
   have q74 := @Cash.Proof.cLeaf (Scale.R G) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q6)) q74
   have q76 := @Cash.Proof.normSub (Scale.R G) q5 (Sub.dim U) (Sub.dim q6) q41 q32 (Cash.Proof.node q32 q41) (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim U)) q75 (@Cash.Proof.ajs (Scale.R G) q5 q41 q32)
   have q77 := @Cash.Proof.cLeaf (Scale.R G) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim q7)) q77
   have q79 := @Cash.Proof.normSub (Scale.R G) q5 (Sub.dim V) (Sub.dim q7) q42 q36 (Cash.Proof.node q42 q36) (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim V)) q78 (@Cash.Proof.aj (Scale.R G) q5 q42 q36)
   have q80 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q42 q32) (Cash.Proof.node q41 q36)
   have q81 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q32 q42) (@Cash.Proof.aj (Scale.R G) q5 q41 q36) q80
   have q82 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf (Scale.R G) q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q85 := @Cash.Proof.cLeaf (Scale.R G) q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @Cash.Proof.cLeaf (Scale.R G) q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   let q88 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre (Sub.dim V) (nat_lit 1) Cash.Proof.eps)
   have q89 := @Cash.Proof.both (Scale.R G) q5 (Cash.Proof.node q42 q32) (Cash.Proof.node q41 q36) (Cash.Proof.node q88 q9) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q87
     (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q90 := @Cash.Proof.normNeg _ q5 (Sub.leak U U' + (Sub.dim V - Sub.dim q7)) _ _ (@Cash.Proof.normAdd _ q5 _ _ _ _ _ q76 q79 q81) q89
   let q91 := Cash.Proof.node q11 q45
   have q92 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q91
   have q93 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q45 q11) q92
   let q94 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q40) q91
   have q95 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q93 (@Cash.Proof.aj (Scale.R G) q5 q47 q94)
   let q96 := Cash.Proof.node q47 q94
   have q97 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q95 (@Cash.Proof.aj (Scale.R G) q5 q68 q96)
   let q98 := Cash.Proof.node q62 q9
   have q99 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q62 q9) (@Cash.Proof.aj (Scale.R G) q5 q88 q98)
   have q100 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q88 q98) (Cash.Proof.node q68 q96)
   have q101 := @Cash.Proof.normSub _ q5 (Sub.leak q2 (stop f U' V') + (Sub.dim q3 - q64)) _ _ _ _ q73 q90 (@Cash.Proof.both _ q5 _ _ _ _ _ _ _ q99 q97 q100)
   have q103 := @Cash.Proof.cLeaf (Scale.R G) q5 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.left0 (Scale.R G) q5 q62 q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) Cash.Proof.z q9 q103 (@Cash.Proof.azl (Scale.R G) q5 q9)
   have q105 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q104 (@Cash.Proof.aj (Scale.R G) q5 q88 q9)
   let q106 := Cash.Proof.node q68 q23
   have q107 := @Cash.Proof.left0 _ q5 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q68 q23) (@Cash.Proof.aj (Scale.R G) q5 q106 q96)
   have q108 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q88 q9) (Cash.Proof.node q106 q96)
   have q109 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q105 q107 q108
   have q110 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) q23
   have q111 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q59 (@Cash.Proof.normNeg _ q5 _ _ _ q13 q21) q110
   have q112 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q111 (Sub.dim_mono h)
   have q113 := @Cash.Proof.left1 (Scale.R G) q5 q88 q9 q22 q25 (Cash.Proof.node q88 q25) (@Cash.Proof.ajs (Scale.R G) q5 q9 q22) (@Cash.Proof.aj (Scale.R G) q5 q88 q25)
   have q114 := @Cash.Proof.cLeaf (Scale.R G) q5 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.left0 (Scale.R G) q5 q68 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) Cash.Proof.z q23 q114 (@Cash.Proof.azl (Scale.R G) q5 q23)
   have q116 := @Cash.Proof.left0 _ q5 _ _ _ _ _ q115 (@Cash.Proof.aj (Scale.R G) q5 q23 q96)
   have q117 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q88 q25) (Cash.Proof.node q23 q96)
   have q118 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q113 q116 q117
   have q119 := @Cash.Proof.ajs (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q22
   have q120 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q64) (@Cash.Proof.normNeg _ q5 _ _ _ q14 q20) q119
   have q121 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q120 (Sub.dim_mono k)
   have q123 := @Cash.Proof.right0 (Scale.R G) q5 q88 q25 q42 Cash.Proof.z q25 q82 (@Cash.Proof.azl (Scale.R G) q5 q25)
   have q124 := @Cash.Proof.cLeaf (Scale.R G) q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.cLeaf (Scale.R G) q5 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.right1 (Scale.R G) q5 q11 q45 q52 Cash.Proof.z q11 q125 (@Cash.Proof.azr (Scale.R G) q5 q11)
   have q127 := @Cash.Proof.both (Scale.R G) q5 q41 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q91 Cash.Proof.z q11 q11 q85 q126 (@Cash.Proof.azl (Scale.R G) q5 q11)
   have q128 := @Cash.Proof.both (Scale.R G) q5 q53 q54 q47 q94 Cash.Proof.z q11 q11 q124 q127 (@Cash.Proof.azl (Scale.R G) q5 q11)
   have q129 := @Cash.Proof.right1 (Scale.R G) q5 q23 q96 (Cash.Proof.node q53 q54) q11 (Cash.Proof.node q23 q11) q128 (@Cash.Proof.aj (Scale.R G) q5 q23 q11)
   have q130 := @Cash.Proof.both (Scale.R G) q5 q42 (Cash.Proof.node q53 q54) (Cash.Proof.node q88 q25) (Cash.Proof.node q23 q96) q25 (Cash.Proof.node q23 q11) (Cash.Proof.node q25 (Cash.Proof.node q23 q11)) q123 q129 q26
   have q132 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q20 q83 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q133 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q21 q86 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q134 := @Cash.Proof.both (Scale.R G) q5 (Cash.Proof.node q18 q32) (Cash.Proof.node q16 q36) q25 (Cash.Proof.node q23 q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q132 q133 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q136 := fun (q1 : ¬Sub.leak q2 (stop f U' V') + Sub.leak q3 (pass f U' V') ≤ Sub.leak U U' + Sub.leak V V') => have q102 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q101 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q122 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd _ q5 _ _ _ _ _ q102 q112 q109) q121 q118 :); have q131 := (@Cash.Proof.hadd _ q5 _ Cash.Proof.Kind.gt _ _ _ q58 q122 q130 :);
     have q135 := (@Cash.Proof.hadd _ q5 _ Cash.Proof.Kind.gt _ _ _ q39 q131 q134 :); (@Cash.Proof.hfalse _ q5 q135 :)
   exact Classical.byContradiction q136)

theorem delta_stop_pass :
    (f.stop U V).delta (f.stop U' V') + (f.pass U V).delta (f.pass U' V') ≤
      U.delta U' + V.delta V' := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := stop f U V
   let q3 := stop f U' V'
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak U U')
   have q7 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak V V')
   let q8 := Cash.Proof.pre (Sub.leak U U') (nat_lit 1) Cash.Proof.eps
   let q9 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8
   let q10 := Cash.Proof.pre (Sub.leak V V') (nat_lit 1) Cash.Proof.eps
   let q11 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
   have q12 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q6 q7 (@Cash.Proof.ajs (Scale.R G) q5 q9 q11)
   have q13 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak q2 q3)
   let q14 := Sub.leak (pass f U V) (pass f U' V')
   let q15 := Cash.Proof.pre (Sub.leak q2 q3) (nat_lit 1) Cash.Proof.eps
   let q16 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
   let q17 := Cash.Proof.pre q14 (nat_lit 1) Cash.Proof.eps
   let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
   have q19 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q13 (@Cash.Proof.normAtom (Scale.R G) q5 q14) (@Cash.Proof.ajs (Scale.R G) q5 q16 q18)
   have q20 := @Cash.Proof.cLeaf (Scale.R G) q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := @Cash.Proof.cLeaf (Scale.R G) q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q22 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q17
   let q23 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q15
   have q24 := @Cash.Proof.both (Scale.R G) q5 q18 q16 q22 q23 Cash.Proof.z Cash.Proof.z Cash.Proof.z q20 q21 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   let q25 := Cash.Proof.node q9 q23
   have q26 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q9 q23) (@Cash.Proof.aj (Scale.R G) q5 q22 q25)
   have q27 := @Cash.Proof.aj (Scale.R G) q5 q11 (Cash.Proof.node q22 q25)
   have q28 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q12 (@Cash.Proof.normNeg _ q5 _ _ _ q19 q24) (@Cash.Proof.left1 _ q5 _ _ _ _ _ q26 q27)
   have q29 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q28 (@leak_stop_pass G κC C X Y f U U' V V')
   have q30 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak q3 q2)
   let q31 := Cash.Proof.pre (Sub.leak q3 q2) (nat_lit 1) Cash.Proof.eps
   let q32 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q31
   have q33 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q13 q30 (@Cash.Proof.ajs (Scale.R G) q5 q16 q32)
   let q34 := Sub.leak (pass f U' V') (pass f U V)
   let q35 := Cash.Proof.pre q34 (nat_lit 1) Cash.Proof.eps
   let q36 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q35
   have q37 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q14) (@Cash.Proof.normAtom (Scale.R G) q5 q34) (@Cash.Proof.ajs (Scale.R G) q5 q18 q36)
   let q38 := Cash.Proof.node q18 q16
   have q39 := @Cash.Proof.right1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q16 q18) (@Cash.Proof.aj (Scale.R G) q5 q36 q38)
   have q40 := @Cash.Proof.aj (Scale.R G) q5 q32 (Cash.Proof.node q36 q38)
   have q41 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q33 q37 (@Cash.Proof.left1 _ q5 _ _ _ _ _ q39 q40)
   have q42 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak U' U)
   let q43 := Cash.Proof.pre (Sub.leak U' U) (nat_lit 1) Cash.Proof.eps
   let q44 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q43
   have q45 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q6 q42 (@Cash.Proof.ajs (Scale.R G) q5 q9 q44)
   have q46 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.leak V' V)
   let q47 := Cash.Proof.pre (Sub.leak V' V) (nat_lit 1) Cash.Proof.eps
   let q48 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q47
   have q49 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q7 q46 (@Cash.Proof.aj (Scale.R G) q5 q11 q48)
   have q50 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q11 q44) (Cash.Proof.node q9 q48)
   have q51 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q44 q11) (@Cash.Proof.aj (Scale.R G) q5 q9 q48) q50
   have q52 := @Cash.Proof.cLeaf (Scale.R G) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf (Scale.R G) q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q55 := @Cash.Proof.cLeaf (Scale.R G) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf (Scale.R G) q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q58 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q59 := @Cash.Proof.normNeg _ q5 (Sub.delta U U' + (Sub.leak V V' + Sub.leak V' V)) _ _ (@Cash.Proof.normAdd _ q5 _ _ _ _ _ q45 q49 q51) q58
   have q60 := @Cash.Proof.ajs (Scale.R G) q5 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   let q61 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
   let q62 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q47) q16
   have q63 := @Cash.Proof.right1 _ q5 _ _ _ _ _ q60 (@Cash.Proof.aj (Scale.R G) q5 q61 q62)
   let q64 := Cash.Proof.node q61 q62
   have q65 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q63 (@Cash.Proof.aj (Scale.R G) q5 q18 q64)
   let q66 := Cash.Proof.node q18 q64
   have q67 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q65 (@Cash.Proof.aj (Scale.R G) q5 q36 q66)
   have q68 := @Cash.Proof.aj (Scale.R G) q5 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   let q69 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q10
   let q70 := Cash.Proof.node q32 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q43)
   have q71 := @Cash.Proof.right1 _ q5 _ _ _ _ _ q68 (@Cash.Proof.aj (Scale.R G) q5 q69 q70)
   have q72 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q69 q70) (Cash.Proof.node q36 q66)
   have q73 := @Cash.Proof.normSub _ q5 (Sub.delta q2 q3 + (q14 + q34)) _ _ _ _ q41 q59 (@Cash.Proof.both _ q5 _ _ _ _ _ _ _ q71 q67 q72)
   have q75 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ q42 q46 (@Cash.Proof.aj (Scale.R G) q5 q44 q48)
   have q76 := @Cash.Proof.normAdd (Scale.R G) q5 (Sub.leak q3 q2) q34 q32 q36 (Cash.Proof.node q32 q36) q30 (@Cash.Proof.normAtom (Scale.R G) q5 q34) (@Cash.Proof.aj (Scale.R G) q5 q32 q36)
   have q77 := @Cash.Proof.cLeaf (Scale.R G) q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf (Scale.R G) q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q79 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q31
   let q80 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q35
   have q81 := @Cash.Proof.both (Scale.R G) q5 q32 q36 q79 q80 Cash.Proof.z Cash.Proof.z Cash.Proof.z q77 q78 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q82 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q79 q44) (Cash.Proof.node q80 q48)
   have q83 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q5 q44 q79) (@Cash.Proof.ajs (Scale.R G) q5 q48 q80) q82
   have q84 := @Cash.Proof.normSub _ q5 _ _ _ _ _ q75 (@Cash.Proof.normNeg _ q5 _ _ _ q76 q81) q83
   have q85 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q84 (@leak_stop_pass G κC C X Y f U' U V' V)
   have q86 := @Cash.Proof.cLeaf (Scale.R G) q5 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := @Cash.Proof.left0 (Scale.R G) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q16 q48 Cash.Proof.z q16 q86 (@Cash.Proof.azl (Scale.R G) q5 q16)
   let q88 := Cash.Proof.node q61 q16
   have q89 := @Cash.Proof.left1 (Scale.R G) q5 q61 q62 q48 q16 q88 q87 (@Cash.Proof.aj (Scale.R G) q5 q61 q16)
   have q90 := @Cash.Proof.left1 _ q5 _ _ _ _ _ q89 (@Cash.Proof.aj (Scale.R G) q5 q18 q88)
   let q91 := Cash.Proof.node q18 q88
   have q92 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q78 q90 (@Cash.Proof.azl (Scale.R G) q5 q91)
   have q93 := @Cash.Proof.cLeaf (Scale.R G) q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q77 q93 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q95 := @Cash.Proof.left1 (Scale.R G) q5 q69 q70 (Cash.Proof.node q79 q44) Cash.Proof.z q69 q94 (@Cash.Proof.azr (Scale.R G) q5 q69)
   have q96 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q95 q92 (@Cash.Proof.aj (Scale.R G) q5 q69 q91)
   have q97 := @Cash.Proof.cLeaf (Scale.R G) q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Scale.R G) q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := @Cash.Proof.both (Scale.R G) q5 q9 q23 q61 q16 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q98 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q100 := @Cash.Proof.both (Scale.R G) q5 q22 q25 q18 q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q99 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q101 := @Cash.Proof.both (Scale.R G) q5 q11 (Cash.Proof.node q22 q25) q69 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q100 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
   have q103 := fun (q1 : ¬Sub.delta q2 q3 + Sub.delta (pass f U V) (pass f U' V') ≤ Sub.delta U U' + Sub.delta V V') => have q74 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q73 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q102 := (@Cash.Proof.hadd _ q5 _ Cash.Proof.Kind.gt _ _ _ q29 (@Cash.Proof.hadd _ q5 _ _ _ _ _ q74 q85 q96) q101 :); (@Cash.Proof.hfalse _ q5 q102 :)
   exact Classical.byContradiction q103)

theorem stop_le : f.stop U V ≤ U := inf_le_left
theorem le_pass : V ≤ f.pass U V := le_sup_right
theorem image_stop : f.image (f.stop U V) ≤ V := image_le.mpr inf_le_right
theorem image_le_pass : f.image U ≤ f.pass U V := le_sup_left

@[simp] theorem mem_stop {U : X.Sub} {V : Y.Sub} {s : Obs G} {x : X.El s} :
    x ∈ₕ f.stop U V ↔ x ∈ₕ U ∧ f x ∈ₕ V := by simp [stop]

@[simp] theorem stop_bot : f.stop U ⊥ = U ⊓ f.ker := by simp [stop]
@[simp] theorem pass_bot : f.pass U ⊥ = f.image U := by simp [pass]

@[simp] theorem id_stop : (id X).stop U U' = U ⊓ U' := by ext; simp
@[simp] theorem id_pass : (id X).pass U U' = U ⊔ U' := by
  have h : (id X).image U = U := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  rw [pass,h]

theorem delta_image_le : (f.image U).delta (f.image U') ≤ U.delta U' :=
  add_le_add (f.leak_image_le ..) (f.leak_image_le ..)

theorem Injective.delta_image {f : X ⟶ₕ Y} (h : f.Injective) :
    (f.image U).delta (f.image U') = U.delta U' := by simp [Sub.delta, h.leak_image]

end Hom
end OAI.NumberTheory.RankCircuits.HX
