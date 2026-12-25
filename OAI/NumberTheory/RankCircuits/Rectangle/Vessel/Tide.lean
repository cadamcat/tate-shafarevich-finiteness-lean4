-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

section
open HX.Obj
variable {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z : C.Obj}

lemma tide_cost {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    {i : X ⟶ₕ Y} {r : Y ⟶ₕ X}
    (split : r.comp i = Hom.id _) (arc : r.comp b = a.comp r)
    (extends' : g.comp i = f) (full : (g.comp b).Surjective) :
    Z.dim - (f.comp a).rank ≤ Y.dim - X.dim := by
  have si {o} (x : X.El o) : r (i x) = x := by simpa using Hom.congr split x
  have decomp : (g.image r.ker) ⊔ (f.comp a).range = ⊤ := by
    refine top_unique (fun _ z _ => Sub.mem_sup.mpr ?_)
    obtain ⟨y,rfl⟩ := full z
    have k : b y - i (a (r y)) ∈ₕ r.ker := by
      simpa [Hom.mem_ker,si,sub_eq_zero] using Hom.congr arc y
    exact ⟨_,Hom.mem_image.mpr ⟨_,k,rfl⟩,_,(f.comp a).apply_mem_range (r y),
      by rw [← extends']; simp⟩
  have m := Sub.dim_inf_add_sup (g.image r.ker) (f.comp a).range
  have rk : r.Surjective := by intro _ x; exact ⟨_,si x⟩
  have d := r.dim_ker_add_range
  rw [decomp,Sub.dim_top] at m
  rw [rk.range,Sub.dim_top] at d
  unfold Hom.rank
  linarith [(g.image r.ker ⊓ (f.comp a).range).dim_nonneg,g.dim_image_le r.ker]

end

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

lemma tide {Y : z.H.Obj} {f : z.Vy x p ⟶ₕ Y} {a b : ℝˢ}
    (hp : z.Has p) (hx : z.Width x)
    (h : ∀ y, z.Width y → z.G.res x < z.G.res y →
      ∃ g : z.Vy y p ⟶ₕ Y, g.comp (z.vy p x y 1) = f ∧ (g.comp (z.lunar p y a b)).Surjective) :
    (f.comp (z.lunar p x a b)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank]
  by_contra! e
  let r := (f.comp (z.lunar p x a b)).rank
  change r < Y.dim at e
  obtain ⟨d,pos,sm,gap⟩ : ∃ d, 0 < d ∧ d ≤ 1 ∧ (z.B*z.unit)*d < Y.dim - r := by
    exact ⟨min 1 ((Y.dim-r)/(2*(z.B*z.unit))), by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 := z.toChassis
                                                   let q3 := q2.G
                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q5 := Params.B q2.toParams
                                                   let q6 := Chassis.unit q2
                                                   let q7 := 2 * (q5 * q6)
                                                   let q8 := (Obj.dim Y - r) / q7
                                                   let q9 := min 1 q8
                                                   have q11 := @Scale.instIsStrictOrderedRingR q3
                                                   let q12 : (Cash.Proof.Setup (Scale.R q3)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q11 }
                                                   let q13 := min 1 q8
                                                   let q14 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                   have q15 := @Cash.Proof.cLeaf (Scale.R q3) q12 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q3) q12 q9) q15
                                                   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                   have q18 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17
                                                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R q3) q12) q16 q18
                                                   have q21 := fun (q10 : q13 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q10
                                                   let q23 := q7⁻¹
                                                   let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
                                                   let q25 := Hom.rank (Hom.comp f (lunar z p x a b))
                                                   have q26 := Cash.Proof.preL q25 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q24)
                                                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 (@Eq.refl Bool true)
                                                   have q28 := Cash.Proof.preL (Obj.dim Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q24)
                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                                                   let q30 := Cash.Proof.pre q25 1 q24
                                                   let q31 := Cash.Proof.pre (Obj.dim Y) 1 q24
                                                   have q32 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
                                                   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _)
                                                     (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom _ _ _) (Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q32)
                                                   have q34 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ q7) q33) q16 (@Cash.Proof.aj _ _ _ q17)
                                                   have q36 := fun (q22 : q13 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q22
                                                   have q37 := And.right (@Cash.Rules.min_rule (Scale.R q3) q12 1 q8)
                                                   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R q3) q12 Cash.Proof.eps) (@Eq.refl Bool true)
                                                   have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q14) (@Eq.refl Bool true)
                                                   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                   have q42 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41
                                                   have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom _ _ q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (@B_pos _)
                                                   have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q6 _ _ _ _ (@Cash.Proof.normAtom _ _ q6) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (@unit_pos qi1 _ qi2)
                                                   let q46 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                   have q47 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q46)
                                                   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
                                                   have q51 := fun (q49 : 0 < q23) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q23 _ _ _ _ (@Cash.Proof.normAtom _ _ q23) (@Cash.Proof.normNeg _ _ _ _ _
                                                     (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q49
                                                   have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom _ _ q5) (@Cash.Proof.normAtom _ _ q6) q48
                                                   let q54 := Cash.Proof.pre q5 1 q46
                                                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R q3) q12 q54) (@Eq.refl Bool true)
                                                   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R q3) q12 2) q53 q55
                                                   have q57 := @Cash.Proof.cLeaf (Scale.R q3) q12 q54 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero _ _) (Cash.Proof.normNeg _ _ _ q56 q57) (@Cash.Proof.azl _ _ _)
                                                   have q60 := fun (q52 : q7 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 q52
                                                   have q61 := And.right (And.right (@Cash.Rules.inv_rule _ _ q7))
                                                   let q63 := Cash.Proof.leaf ⟨0, 2, 0⟩ q54
                                                   have q64 := @Cash.Proof.hpos (Scale.R q3) q12 (⟨2, 0, 0⟩) rfl
                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q54) (@Eq.refl Bool true)
                                                   have q66 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q44 q45 q48) q64 q65
                                                   have q67 := @Cash.Proof.cLeaf (Scale.R q3) q12 q54 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q69 := fun (q62 : Cash.Proof.Holds Cash.Proof.Kind.ge q63) => have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q66 q67 :); (Cash.Proof.hfalse q68 :)
                                                   have q70 := Or.resolve_right (Or.imp q51 q60 (And.left q61)) q69
                                                   have q71 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q24)
                                                   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q71) (@Eq.refl Bool true)
                                                   have q73 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q44 q45 q48) q70 q72
                                                   let q74 := Cash.Proof.pre q5 1 (Cash.Proof.pre q6 1 q24)
                                                   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q74) (@Eq.refl Bool true)
                                                   have q76 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q73 q64 q75
                                                   have q79 := fun (q77 : q7 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q77
                                                   have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q71) rfl
                                                   have q82 := Cash.Proof.normMul _ _ _ _ _ q56 (@Cash.Proof.normAtom (Scale.R q3) q12 q23) q81
                                                   have q83 := @Cash.Proof.cLeaf (Scale.R q3) q12 q74 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q84 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q74)
                                                   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R q3) q12) (Cash.Proof.normNeg _ _ _ q82 q83) q84
                                                   have q87 := fun (q80 : q7 * q23 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q80
                                                   have q90 := fun (q88 : Cash.Proof.Holds Cash.Proof.Kind.eq q63) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q63 _ _ q88 q66 q67)
                                                   have q91 := Or.resolve_left (Or.imp q79 q87 (And.right (And.right q61))) q90
                                                   have q92 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q76 q91 (@Cash.Proof.right1 _ _ _ _ _ _ _ q83 (@Cash.Proof.azr _ _ _))
                                                   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q30) (@Eq.refl Bool true)
                                                   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q31) (@Eq.refl Bool true)
                                                   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                                                   have q102 := Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj (Scale.R q3) q12 q100 q101)
                                                   have q103 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.node q100 q101) q41
                                                   have q105 := @Cash.Proof.normAtom (Scale.R q3) q12 (Obj.dim Y)
                                                   let q106 := Cash.Proof.pre q25 1 Cash.Proof.eps
                                                   have q107 := @Cash.Proof.cLeaf (Scale.R q3) q12 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q3) q12 q25) q107
                                                   have q109 := @Cash.Proof.ajs (Scale.R q3) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Obj.dim Y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
                                                   have q110 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q105 q108 q109) e
                                                   have q111 := Cash.Proof.hmul _ _ _ _ _ q110 q70 (Cash.Proof.mulL _ _ _ _ _ _ q27 q29 q32)
                                                   have q114 := fun (q1 : ¬0 < q9) => have q93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q9 _ q17 q17 (@Cash.Proof.normZero _ _) q16 (@Cash.Proof.azl _ _ q17))
                                                     (@Cash.Proof.negLT _ _ _ q9 q1) :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q92 q93 q18 :); have q96 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17)) => have q43 := (Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q42) :);
                                                     have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q94 (@Cash.Proof.both _ _ _ q41 _ q17 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q15 (@Cash.Proof.azl _ _ _)) :);
                                                     (Cash.Proof.hfalse q95 :) :); have q97 := (Or.resolve_left (Or.imp q21 q36 (And.right q37)) q96 :); have q104 := (Cash.Proof.heqMul _ _ _ q97
                                                     (Cash.Proof.mulL _ _ _ _ _ _ q102 q40 q103) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q111 q93 (@Cash.Proof.aj _ _ _ q17) :);
                                                     have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q104 q112 (@Cash.Proof.both _ _ _ q41 _ q17 _ _ _ (@Cash.Proof.both _ _ q100 q101 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q30 _ _
                                                     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) q15 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q113 :)
                                                   exact Classical.byContradiction q114), min_le_left .., by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qi1 qi2
                                                                                                              let q2 := z.toChassis
                                                                                                              let q3 := q2.G
                                                                                                              let q4 := Params.B q2.toParams
                                                                                                              let q5 := Chassis.unit q2
                                                                                                              let q6 := q4 * q5
                                                                                                              have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q8 := 2 * q6
                                                                                                              let q9 := (Obj.dim Y - r) / q8
                                                                                                              let q10 := min 1 q9
                                                                                                              have q11 := @Scale.instIsStrictOrderedRingR q3
                                                                                                              let q12 : (Cash.Proof.Setup (Scale.R q3)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q11 }
                                                                                                              let q13 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                                                              have q14 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q13)
                                                                                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
                                                                                                              have q16 := @Cash.Proof.normMul _ q12 _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R q3) q12 q4) (@Cash.Proof.normAtom
                                                                                                                (Scale.R q3) q12 q5) q15
                                                                                                              let q17 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                                                              have q18 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q17)
                                                                                                              have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q18) (@Eq.refl Bool true)
                                                                                                              have q20 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom _ _ q10) q19
                                                                                                              have q21 := @Cash.Proof.normAtom (Scale.R q3) q12 (Obj.dim Y)
                                                                                                              let q22 := Hom.rank (Hom.comp f (lunar z p x a b))
                                                                                                              let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
                                                                                                              have q24 := @Cash.Proof.cLeaf (Scale.R q3) q12 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q3) q12 q22) q24
                                                                                                              let q26 := Cash.Proof.pre (Obj.dim Y) 1 Cash.Proof.eps
                                                                                                              let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                                                                              have q28 := @Cash.Proof.ajs (Scale.R q3) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q27
                                                                                                              have q29 := @Cash.Proof.cLeaf (Scale.R q3) q12 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have q30 := @Cash.Proof.cLeaf (Scale.R q3) q12 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Scale.R q3) q12 Cash.Proof.z)
                                                                                                              have q32 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q25 q28) q31
                                                                                                              have q33 := Cash.Proof.normSub _ _ _ _ _ q20 q32 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                                                                                (@Cash.Proof.aj _ _ _ _))
                                                                                                              have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom
                                                                                                                (Scale.R q3) q12 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Scale.R q3) q12 Cash.Proof.z))
                                                                                                                (@Cash.Proof.azr _ _ _)) (@B_pos _)
                                                                                                              have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom
                                                                                                                (Scale.R q3) q12 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Scale.R q3) q12 Cash.Proof.z))
                                                                                                                (@Cash.Proof.azr _ _ _)) (@unit_pos qi1 _ qi2)
                                                                                                              let q37 := q8⁻¹
                                                                                                              let q38 := Cash.Proof.pre q37 1 Cash.Proof.eps
                                                                                                              have q39 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q38)
                                                                                                              have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q39 (@Eq.refl Bool true)
                                                                                                              have q41 := Cash.Proof.preL (Obj.dim Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q38)
                                                                                                              have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                                                                                                              let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q38)
                                                                                                              let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Obj.dim Y) 1 q38)
                                                                                                              have q45 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj (Scale.R q3) q12 q43 q44)
                                                                                                              have q46 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q25 q28) (@Cash.Proof.normAtom _ _ _) q45
                                                                                                              have q47 := @Cash.Proof.cLeaf (Scale.R q3) q12 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R q3) q12 q10) q47
                                                                                                              let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                                                                                              have q50 := @Cash.Proof.aj (Scale.R q3) q12 q43 (Cash.Proof.node q44 q49)
                                                                                                              have q51 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R q3) q12 q44 q49) q50
                                                                                                              have q52 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ q8) q46) q48 q51
                                                                                                              have q53 := And.right (@Cash.Rules.min_rule (Scale.R q3) q12 1 q9)
                                                                                                              have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left q53)
                                                                                                              have q55 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R q3) q12 q38)
                                                                                                              have q56 := Cash.Proof.preR q22 _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q55)
                                                                                                              have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 (@Eq.refl Bool true)
                                                                                                              have q58 := Cash.Proof.preR (Obj.dim Y) _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q55)
                                                                                                              have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
                                                                                                              have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q18) rfl
                                                                                                              let q61 := Cash.Proof.pre q4 1 (Cash.Proof.pre q5 1 q38)
                                                                                                              let q62 := Cash.Proof.pre (Obj.dim Y) 1 q61
                                                                                                              let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                                                                              let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre q5 1 q17))
                                                                                                              have q65 := Cash.Proof.mulR _ _ _ _ _ _ q59 q60 (@Cash.Proof.aj (Scale.R q3) q12 q63 q64)
                                                                                                              let q66 := Cash.Proof.pre q22 1 q61
                                                                                                              have q67 := @Cash.Proof.ajs (Scale.R q3) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.node q63 q64)
                                                                                                              have q68 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q15) q54
                                                                                                                (Cash.Proof.mulR _ _ _ _ _ _ q57 q65 q67)
                                                                                                              let q70 := Cash.Proof.pre q4 1 q13
                                                                                                              have q71 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R q3) q12 q70)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R q3) q12 2) q16 q71
                                                                                                              have q73 := @Cash.Proof.cLeaf (Scale.R q3) q12 q70 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero _ _) (Cash.Proof.normNeg _ _ _ q72 q73) (@Cash.Proof.azl _ _ _)
                                                                                                              have q76 := fun (q69 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q74 q69
                                                                                                              have q78 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q55) rfl
                                                                                                              have q79 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAtom (Scale.R q3) q12 q37) q78
                                                                                                              have q80 := @Cash.Proof.cLeaf (Scale.R q3) q12 q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                              have q81 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q61)
                                                                                                              have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R q3) q12) (Cash.Proof.normNeg _ _ _ q79 q80) q81
                                                                                                              have q84 := fun (q77 : q8 * q37 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q77
                                                                                                              have q85 := And.right (And.right (@Cash.Rules.inv_rule _ _ q8))
                                                                                                              have q87 := @Cash.Proof.hpos (Scale.R q3) q12 (⟨2, 0, 0⟩) rfl
                                                                                                              have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q70)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have q89 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q15) q87 q88
                                                                                                              have q90 := @Cash.Proof.cLeaf (Scale.R q3) q12 q70 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                              have q92 := fun (q86 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 2, 0⟩ q70)) =>
                                                                                                                have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q86 q89 q90 :); (Cash.Proof.hfalse q91 :)
                                                                                                              have q93 := Or.resolve_left (Or.imp q76 q84 (And.right (And.right q85))) q92
                                                                                                              have q94 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR (Scale.R q3) q12 q61)
                                                                                                              have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q94 (@Eq.refl Bool true)
                                                                                                              have q96 := Cash.Proof.preR (Obj.dim Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R q3) q12 q61)
                                                                                                              have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q96 (@Eq.refl Bool true)
                                                                                                              let q98 := Cash.Proof.leaf ⟨0, 2, 0⟩ q66
                                                                                                              let q99 := Cash.Proof.leaf ⟨2, 0, 0⟩ q62
                                                                                                              have q100 := Cash.Proof.mulR _ _ _ _ _ _ q95 q97 (@Cash.Proof.ajs (Scale.R q3) q12 q98 q99)
                                                                                                              have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R q3) q12 q23)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R q3) q12 q26)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                                                                                              let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                                                                                              have q105 := Cash.Proof.mulR _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj (Scale.R q3) q12 q103 q104)
                                                                                                              have q106 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.node q99 q103) (Cash.Proof.node q98 q104)
                                                                                                              have q107 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R q3) q12 q103 q99) (@Cash.Proof.ajs
                                                                                                                (Scale.R q3) q12 q104 q98) q106
                                                                                                              have q108 := Cash.Proof.heqMul _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q105 q100 q107)
                                                                                                              have q109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q62)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q23)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                                                                              let q112 := Cash.Proof.leaf ⟨0, 1, 1⟩ q23
                                                                                                              have q113 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj (Scale.R q3) q12 q111 q112)
                                                                                                              have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q66)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q26)
                                                                                                                (@Eq.refl Bool true)
                                                                                                              let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                                                                              let q117 := Cash.Proof.leaf ⟨1, 0, 1⟩ q26
                                                                                                              have q118 := Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@Cash.Proof.aj (Scale.R q3) q12 q116 q117)
                                                                                                              have q119 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.node q111 q112) (Cash.Proof.node q116 q117)
                                                                                                              have q120 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q113 q118 q119)
                                                                                                              have q121 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q68 q120 (@Cash.Proof.both _ _ _ _ _ _ _ q117 _
                                                                                                                (@Cash.Proof.both _ _ q63 q64 q111 q112 _ _ _ (@Cash.Proof.cLeaf _ _ q62 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ q64 q112)
                                                                                                                (@Cash.Proof.azl _ _ _)) (@Cash.Proof.right0 _ _ q116 q117 _ _ q117 (@Cash.Proof.cLeaf _ _ q66 _ _ (@Eq.refl Bool true))
                                                                                                                (@Cash.Proof.azl _ _ q117)) (@Cash.Proof.aj _ _ _ q117))
                                                                                                              have q122 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q25 q28) e
                                                                                                              have q123 := @Cash.Proof.hpos (Scale.R q3) q12 (⟨1, 0, 1⟩) rfl
                                                                                                              have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q23) rfl
                                                                                                              have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R q3) q12 q26) rfl
                                                                                                              have q126 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj (Scale.R q3) q12 q112 q117)
                                                                                                              have q127 := @Cash.Proof.aLeaf (Scale.R q3) q12 q23 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                                                                              have q128 := Cash.Proof.left1 _ _ _ _ _ q127 (@Cash.Proof.aj (Scale.R q3) q12 q64 q27)
                                                                                                              have q129 := @Cash.Proof.aLeaf (Scale.R q3) q12 q26 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                                                                              have q130 := @Cash.Proof.aj (Scale.R q3) q12 (Cash.Proof.node q64 q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
                                                                                                              have q131 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q121 (Cash.Proof.hmul _ _ _ _ _ q122 q123 q126)
                                                                                                                (Cash.Proof.both _ _ _ _ _ _ _ q128 q129 q130)
                                                                                                              have q133 := fun (q1 : ¬q6 * q10 < Obj.dim Y - r) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33
                                                                                                                (@Cash.Proof.negLT _ _ _ _ q1) :); have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q131
                                                                                                                (@Cash.Proof.both _ _ _ q104 _ _ _ _ _ (@Cash.Proof.both _ _ _ q103 q64 q27 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _
                                                                                                                (@Eq.refl Bool true)) q24 (@Cash.Proof.azl (Scale.R q3) q12 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q26 _ _ (@Eq.refl Bool true))
                                                                                                                (@Cash.Proof.azl (Scale.R q3) q12 Cash.Proof.z)) :); (Cash.Proof.hfalse q132 :)
                                                                                                              exact Classical.byContradiction q133)⟩
  let y := x + d.val
  have hy : z.Width y := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       let q2 := z.toParams
                                       let q3 := q2.toSettings
                                       let q4 := x + Scale.R.val d
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       let q8 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x) fun h => Scale.R.val d) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => q7) fun h =>
                                         Tropic.Op.sub q6 (Scale.R.val d) q7)) }
                                       have q9 := Tropic.spot_intro q6 q8 1 (Scale.R.val d) 11 rfl rfl
                                       have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q8 0 x 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) (@Eq.refl (Hy ℝ) q4)
                                       have q11 := Tropic.Lin.ofZero _ _ true (Scale.R.val d) _ (Tropic.Lin.rzNeg _ _ _ q10)
                                       have q12 := Tropic.Lin.ofGood _ _ true (Scale.R.val d) false _ _ (Tropic.spot_intro q6 q8 0 x 11 rfl rfl) (@And.left _ _ hx)
                                       let q15 := Params.d q2
                                       have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                       have q22 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) q7 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                       let q24 := Tropic.Step.two q6
                                       have q25 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q6 q8 _ q10 _ (@Tropic.Lin.radd q6 q8 _ _ (@Tropic.spot_intro q6 q8 4 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) _ _ q9
                                         (@Tropic.Op.subRow q6 _ q7)))
                                       have q28 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Scale.R.val d)
                                       have q30 := fun (q27 : Tropic.Good q6 false false (Scale.R.val d)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3.G 0) (Scale.R.val d)) (¬Tropic.Good q6 true true (Scale.R.val d)) q28
                                         (Iff.mp (@RTrop.lt _ _ d) pos) (Tropic.Step.of_zero q6 (Scale.R.val d) true q27)
                                       have q38 := Tropic.spot_intro q6 q8 4 (Tropic.Op.sub q6 (Scale.R.val d) q7) 11 rfl rfl
                                       have q39 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val d) (@Scale.R.val q3.G 1)) (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val d) q7)) (Tropic.Op.leSub q6 (Scale.R.val d) q7)
                                         (Iff.mp (@RTrop.le _ d _) sm)
                                       have q51 := fun (q1 : ¬Params.Width q2 q4) => have q47 := (fun (q13 : Tropic.Promo q6 true (Scale.R.val d) q4) => have q18 := (fun (q16 : ¬Tropic.Good q6 true false q4) =>
                                         Tropic.Step.promo_sign _ _ _ _ q13 (Tropic.Step.sign_cover _ _ q16) :); have q20 := (fun (q14 : Tropic.Cmp q6 (Scale.v q15) q4 q7) => have q19 := (@And.intro (0 ≤ q4) (Scale.Mod q15 q4)
                                         (Classical.byContradiction q18) q14 :); (q1 q19 :) :); have q31 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q13) q30 :); have q34 := (fun (q26 : Tropic.Cmp q6 q24 q4 q7) =>
                                         have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) q26 q31 (Tropic.Mag.twoMark q6 (Scale.v q15)) :);
                                         have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) q20 q22 _ q32 (@Tropic.checked q6 q8 _ 11 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q42 := (fun (q23 : ¬Tropic.Cmp q6 q24 q4 x) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q8 0 x 11 rfl rfl) q23 :);
                                         have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q38 q39) :);
                                         (Tropic.Lin.finish q6 q8 true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q6 q8 _ 11 rfl rfl)
                                         (Tropic.Step.promo_sign _ _ _ _ q13) :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q31 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q6 q8 0 x 11 rfl rfl) _ _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) (@And.right _ _ hx) q43 (@Tropic.Mag.rootMark q6 _) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
                                         (@Tropic.Mag.weak q6 q8 _ q24 q4 _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) x _ (Tropic.spot_intro q6 q8 0 x 11 rfl rfl) (Classical.byContradiction q42) q31 (Tropic.Mag.twoMark q6
                                         (Scale.v q15))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) q20 q22 _ q45
                                         (@Tropic.checked q6 q8 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q8 2 q4 11 rfl rfl) q47 :);
                                         have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q48 :);
                                         (Tropic.Lin.finish q6 q8 true (Scale.R.val d) true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q49) 0 (@Tropic.checked q6 q8 _ 11 rfl rfl) (@Iff.mp _ _ q28 (Iff.mp (@RTrop.lt _ _ d) pos)) :)
                                       exact Classical.byContradiction q51)
  have eq : z.G.res y = z.G.res x + d := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       let q2 := z.toSettings
                                                       let q3 := q2.G
                                                       let q4 := x + Scale.R.val d
                                                       let q5 := Scale.res q3 q4
                                                       let q6 := Scale.res q3 x
                                                       let q7 := q6 + d
                                                       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                       let q10 := q2.bar
                                                       let q11 := Tropic.Step.one q9
                                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                       let q13 := Scale.v q2.r
                                                       have q14 := Tropic.Step.cmp_link q9 q13 q10 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                       let q15 := Scale.v q3
                                                       have q16 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (Params.d z.toParams)) q13) (Scale.v q2.h)) q15)
                                                       have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                                       let q18 := Scale.R.val q6
                                                       let q19 := x - q18
                                                       let q20 := Scale.R.val q5
                                                       let q21 := Tropic.Op.sub q9 q20 (q18 + Scale.R.val d)
                                                       let q22 := q4 - q20
                                                       let q23 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q10) (Tropic.fork q9 2 (fun h =>
                                                                                          Scale.v q2.h) fun h => Tropic.Step.cost q9 (Scale.v q2.h))) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q15) fun h => Tropic.Step.cost q9 q15)
                                                                                          (Tropic.fork q9 6 (fun h => x) fun h => q19))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q21) fun h => q18) (Tropic.fork q9 10
                                                         (fun h => Scale.R.val d) fun h => q18 + Scale.R.val d)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q20) fun h => q4) (Tropic.fork q9 14 (fun h => q22) fun h => Tropic.Op.sub q9
                                                         (Scale.R.val d) q11))) }
                                                       have q24 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) (And.right (Settings.on_r q2))
                                                         (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q17)
                                                       have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@gaps_d _))) q14 _ q24 (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       have q26 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                       have q27 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Scale.v q2.h) q11) (@Iff.refl _) (And.left (And.right q26))
                                                       have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q23 _ _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl))) _ (@Tropic.Mag.plus q9 q23 _ _
                                                         (@Tropic.Mag.marked q9 q23 _ _ _ (@Tropic.spot_intro q9 q23 3 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16))) _ (@Tropic.Mag.weak q9 q23 _ _ _ _
                                                         (@Tropic.spot_intro q9 q23 2 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 3 _ 19 rfl rfl) (@Tropic.Step.cost_lb q9 _) (@Tropic.Step.cmp_z q9 q13 _ q11 q27)
                                                         (@Tropic.Mag.twoMark q9 _)))
                                                       have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 2 _ 19 rfl rfl) q27 q14 _ q28
                                                         (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       let q30 := Tropic.Step.two q9
                                                       have q31 := Tropic.spot_intro q9 q23 5 (Tropic.Step.cost q9 q15) 19 rfl rfl
                                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.h) q15 q11) (@Iff.refl _) (@And.right _ _ (And.right q26))
                                                       have q33 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (Params.d z.toParams)) q13) (Scale.v q2.h)) q15)
                                                       have q34 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q9 q23 4 q15 19 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q32) q33
                                                       have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q23 _ q15 _ (@Tropic.spot_intro q9 q23 5 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q15 q16)) _ q34
                                                       have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q23 _ _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl))) _ q35
                                                       have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (And.right q26))) q14 _ q36 (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       have q38 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q29) q37
                                                       have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 14 q22 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 12 q20 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl)
                                                         (Tropic.Op.subRow q9 q4 q20)
                                                       have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 q19 _ (Tropic.spot_intro q9 q23 7 q19 19 rfl rfl) q18 _
                                                         (@Tropic.spot_intro q9 q23 9 q18 19 rfl rfl) x _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) (@Tropic.Op.subRow q9 x q18)))
                                                       have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 x _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q23 10 _ 19 rfl rfl) q4 _ (@Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) rfl)) _ q43
                                                       have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q23 _ (@Tropic.Lin.radd q9 q23 q18 _ (@Tropic.spot_intro q9 q23 9 q18 19 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q23 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 11 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q23 q21 _ (Tropic.spot_intro q9 q23 8 q21 19 rfl rfl) _ _
                                                         (@Tropic.spot_intro q9 q23 11 _ 19 rfl rfl) q20 _ (@Tropic.spot_intro q9 q23 12 q20 19 rfl rfl) (@Tropic.Op.subRow q9 q20 _))) _ q44
                                                       have q49 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q9 q23 _ (@Tropic.Lin.radd q9 q23 _ _ (@Tropic.spot_intro q9 q23 15 _ 19 rfl rfl) q11 _
                                                         (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 10 _ 19 rfl rfl) (@Tropic.Op.subRow q9 _ q11)) _ (@Tropic.Lin.radd q9 q23 x _
                                                         (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 10 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) rfl))
                                                       have q52 := Tropic.spot_intro q9 q23 10 (Scale.R.val d) 19 rfl rfl
                                                       have q53 := Tropic.Lin.ofGood _ _ true (Scale.R.val d) false _ _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) (@And.left _ _ hx)
                                                       have q58 := fun (q51 : ¬Tropic.Promo q9 true (Scale.R.val d) q4) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) q51 :);
                                                         have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q9 q23 _ _ _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 x _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) _ _ q52 q4 _
                                                         (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) rfl))) _ q55 :); (Tropic.Lin.finish q9 q23 true (Scale.R.val d) true (Tropic.Pack.spot (Nat.pow 19 10)) q52 (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                                                                                         (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                         (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q56 0 (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                                                                                         (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ _) (@Iff.mp _ _ (@RTrop.lt q3 _ d) pos)) :)
                                                       have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                                                       have q61 := Tropic.Op.ltNot q9 (Tropic.Step.zero q9) (Scale.R.val d)
                                                       have q63 := fun (q60 : Tropic.Good q9 false false (Scale.R.val d)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) (Scale.R.val d)) (¬Tropic.Good q9 true true
                                                         (Scale.R.val d)) q61 (Iff.mp (@RTrop.lt q3 0 d) pos) (Tropic.Step.of_zero q9 (Scale.R.val d) true q60)
                                                       have q70 := Tropic.spot_intro q9 q23 15 (Tropic.Op.sub q9 (Scale.R.val d) q11) 19 rfl rfl
                                                       have q71 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val d) (@Scale.R.val q3 1)) (Tropic.Good q9 true true (Tropic.Op.sub q9 (Scale.R.val d) q11)) (Tropic.Op.leSub q9
                                                         (Scale.R.val d) q11) (Iff.mp (@RTrop.le q3 d 1) sm)
                                                       have q73 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q58)
                                                       have q77 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q15 (Scale.v (Params.d z.toParams))) q13) (Scale.v q2.h))
                                                       have q78 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q77)
                                                       have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 1 q10 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@gaps_d _))) q14 _ (@Tropic.Mag.weak q9 q23 _ q13 q10 _ (Tropic.spot_intro q9 q23 1 q10 19 rfl rfl) q11 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) (And.right (Settings.on_r q2))
                                                         (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q9 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q77))) (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q23 _ _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl))) _ (@Tropic.Mag.plus q9 q23 _ _
                                                         (@Tropic.Mag.marked q9 q23 _ _ _ (@Tropic.spot_intro q9 q23 3 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q77)) _ (@Tropic.Mag.weak q9 q23 _ q30 _ _
                                                         (@Tropic.spot_intro q9 q23 2 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 3 _ 19 rfl rfl) (@Tropic.Step.cost_lb q9 _) (@Tropic.Step.cmp_z q9 q13 _ q11 q27)
                                                         (@Tropic.Mag.twoMark q9 _)))
                                                       have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 2 _ 19 rfl rfl) q27 q14 _ q83
                                                         (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q23 _ _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl))) _ (@Tropic.Mag.plus q9 q23 _ _
                                                         (@Tropic.Mag.marked q9 q23 _ q15 _ q31 (@Tropic.Mag.leftMark q9 _ q15 _ q78)) _ (@Tropic.Mag.weak q9 q23 _ q30 q15 _ (Tropic.spot_intro q9 q23 4 q15 19 rfl rfl) _ _ q31
                                                         (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q9 _)))
                                                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q15 19 rfl rfl) q32 q14 _ q86
                                                         (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                       have q89 := fun (q47 : ¬Tropic.Cmp q9 q15 q4 q11) => have q66 := (fun (q50 : Tropic.Cmp q9 q30 q4 q11) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) q50 (Tropic.Step.cmp_link _ q30 _ _ q59 q63) (Tropic.Mag.twoMark q9 q15) :);
                                                         have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) q47 q14 _ q64
                                                         (@Tropic.checked q9 q23 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) q66 :);
                                                         have q68 := (Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q67 :); have q75 := (fun (q48 : ¬Tropic.Cmp q9 q30 q4 x) =>
                                                         have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) q48 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 6))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q70 q71) :); (Tropic.Lin.finish q9 q23 true q4 true (Tropic.Pack.spot
                                                         (Nat.pow 19 13)) (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                         (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q72) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) q73 :) :);
                                                         have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q30 _ _ q59 q63) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) (@And.right _ _ hx) q76 (Tropic.Mag.rightMark _ _ _ _ q78) :);
                                                         have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.weak q9 q23 _ q30 q4 _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) x _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl)
                                                         (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q30 _ _ q59 q63) (@Tropic.Mag.twoMark q9 _)) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 13 q4 19 rfl rfl) q47 q14 _ q80 (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                         have q85 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q82) q84 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q87) :)
                                                       have q90 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q89)
                                                       have q91 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q11 q22) (@Iff.refl _) q90
                                                       let q97 := Scale.R.val q7
                                                       have q119 := fun (q1 : ¬q5 = q7) => have q94 := (fun (q92 : Tropic.Good q9 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q7) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q20 _) q92)) :);
                                                         have q98 := (fun (q96 : q20 = q97) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q5 q7) q96) :); have q99 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q5 q7) (Iff.mpr (@Iff.refl _) q98) :);
                                                         have q101 := (fun (q95 : ¬Tropic.Cmp q9 q15 q11 q21) => @Iff.mp _ (¬¬Grow q15 1 (q20 - q97)) (@Iff.refl _) q99 (@Iff.mpr _ _ (@Iff.refl _) q95) :);
                                                         have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 8 q21 19 rfl rfl) (Classical.byContradiction q101) q14
                                                         (Tropic.Mag.rootMark q9 q15) :); have q105 := (fun (q46 : Tropic.Cmp q9 q30 q21 q22) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 8 q21 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q9 q23 14 q22 19 rfl rfl) q46 q94 (Tropic.Mag.twoMark q9 q15) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 14 q22 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) q91 (Tropic.Step.cmp_link _ _ _ _ q46 q94) _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 14 q22 19 rfl rfl) q105 :); have q111 := (fun
                                                         (q41 : ¬Tropic.Cmp q9 q30 q21 q19) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q23 7 q19 19 rfl rfl) q41 :); have q108 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q106 (Tropic.Pack.spot (Nat.pow 19 7)) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ false q21 _ q45) _ q108 :); (Tropic.Lin.finish q9 q23 false q21 false (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q9 q23 8 q21 19 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 19 6)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.spot (Nat.pow 19 7)))) q109 0
                                                         (@Tropic.checked q9 q23 _ 19 rfl rfl) q94 :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q94 :); have q114 := (fun
                                                         (q40 : ¬Tropic.Cmp q9 q15 q11 q19) => have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 7 q19 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) q40 q112 _ (@Tropic.Mag.plus q9 q23 q15 _ q102 _ (@Tropic.Mag.weak q9 q23 q15 q30 q21 _ (Tropic.spot_intro q9 q23 8 q21 19 rfl rfl) q19 _
                                                         (Tropic.spot_intro q9 q23 7 q19 19 rfl rfl) (Classical.byContradiction q111) q94 (Tropic.Mag.twoMark q9 q15))) (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ q113 :) :); have q116 := (fun (q39 : Tropic.Cmp q9 q15 x q11) => @Iff.mp _ (¬Tropic.Cmp q9 q15 q11 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                         (@Scale.res_approx q3 x) q39) (Classical.byContradiction q114) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl) _ _
                                                         (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) q116 q14 _ (@Tropic.Mag.weak q9 q23 _ _ x _ (Tropic.spot_intro q9 q23 6 x 19 rfl rfl) q11 _ (Tropic.spot_intro q9 q23 0 q11 19 rfl rfl)
                                                         (@And.right _ _ hx) (@Tropic.Step.cmp_z q9 q15 x q11 q116) (@Tropic.Mag.leftMark q9 _ _ q13 q17)) (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q117) :)
                                                       exact Classical.byContradiction q119)
  obtain ⟨g,comm,surj⟩ := h y hy (by linarith)

  have l : x ≤ₐ[z.G.v] y := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _
                                let q2 := z.toSettings
                                let q3 := q2.G
                                let q4 := Scale.v q3
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                let q7 := q2.bar
                                let q8 := Tropic.Step.one q6
                                have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                let q10 := Scale.v q2.r
                                have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d z.toParams)) q10) (Scale.v q2.h)) q4)
                                have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                let q14 := y - Scale.R.val (Scale.res q3 y)
                                let q15 := max (x - y) 0
                                let q16 := Tropic.Step.zero q6
                                let q17 := Tropic.Op.sub q6 q15 q16
                                let q18 := x - Scale.R.val (Scale.res q3 x)
                                let q19 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                   (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => q4))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q4) fun h => y)
                                                                   (Tropic.fork q6 7 (fun h => q14) (Tropic.fork q6 8 (fun h => q15) fun h => q17)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => x - y) fun h => x)
                                  (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 q15 (x - y)) (Tropic.fork q6 13 (fun h => q16) fun h => Scale.R.val (Scale.res q3 x)))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Scale.R.val d) fun h =>
                                  Scale.R.val (Scale.res q3 x) + Scale.R.val d) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (Scale.R.val (Scale.res q3 y)) (Scale.R.val (Scale.res q3 x) + Scale.R.val d)) (Tropic.fork q6 18 (fun h =>
                                  Scale.R.val (Scale.res q3 y)) fun h => q18)))) }
                                have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                  (Tropic.Mag.rightMark _ _ _ _ q13)
                                have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q11 _ q20
                                  (@Tropic.checked q6 q19 _ 29 rfl rfl)
                                have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Scale.v q2.h) q8) (@Iff.refl _) (And.left (And.right q22))
                                have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl))) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.marked q6 q19 _ _ _
                                  (@Tropic.spot_intro q6 q19 3 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ (@Tropic.Mag.weak q6 q19 _ _ _ _ (@Tropic.spot_intro q6 q19 2 _ 29 rfl rfl) _ _
                                  (@Tropic.spot_intro q6 q19 3 _ 29 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q10 _ q8 q23) (@Tropic.Mag.twoMark q6 _)))
                                have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 2 _ 29 rfl rfl) q23 q11 _ q24 (@Tropic.checked q6 q19 _ 29 rfl rfl)
                                let q26 := Tropic.Step.two q6
                                have q27 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 q4) 29 rfl rfl
                                have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q4 q8) (@Iff.refl _) (@And.right _ _ (And.right q22))
                                have q29 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d z.toParams)) q10) (Scale.v q2.h)) q4)
                                have q30 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q19 4 q4 29 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q4) (Tropic.Step.cmp_z _ _ _ _ q28) q29
                                have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ q4 _ (@Tropic.spot_intro q6 q19 5 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q4 q12)) _ q30
                                have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl))) _ q31
                                have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q4 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q22))) q11 _ q32
                                  (@Tropic.checked q6 q19 _ 29 rfl rfl)
                                have q34 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q25) q33
                                have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 10 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q6 q19 8 q15 29 rfl rfl)
                                  (@Tropic.Op.subRow q6 q15 _)) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q16 _ (@Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q15 _
                                  (@Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (@Tropic.Op.subRow q6 q15 q16)))
                                have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 29 rfl rfl) y _ (Tropic.spot_intro q6 q19 6 y 29 rfl rfl) x _
                                  (@Tropic.spot_intro q6 q19 11 x 29 rfl rfl) (@Tropic.Op.subRow q6 x y))) _ q38
                                have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 15 _ 29 rfl rfl) _ _
                                  (@Tropic.spot_intro q6 q19 16 _ 29 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 17 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 16 _ 29 rfl rfl) _ _
                                  (@Tropic.spot_intro q6 q19 18 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q14 _ (Tropic.spot_intro q6 q19 7 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 18 _ 29 rfl rfl) y _
                                  (Tropic.spot_intro q6 q19 6 y 29 rfl rfl) (@Tropic.Op.subRow q6 y _))) _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 19 q18 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 14 _ 29 rfl rfl) x _
                                  (@Tropic.spot_intro q6 q19 11 x 29 rfl rfl) (@Tropic.Op.subRow q6 x _))
                                have q42 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
                                have q43 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
                                have q44 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q43
                                have q46 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) rfl
                                have q59 := Tropic.spot_intro q6 q19 15 (Scale.R.val d) 29 rfl rfl
                                have q62 := fun (q60 : ¬Tropic.Good q6 true false (Scale.R.val d)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) (Scale.R.val d)) (¬Tropic.Good q6 true true (Scale.R.val d))
                                  (Tropic.Op.ltNot q6 q16 (Scale.R.val d)) (Iff.mp (@RTrop.lt q3 0 d) pos) (Tropic.Step.sign_cover _ _ q60)
                                have q63 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q59 (Classical.byContradiction q62)
                                have q64 := @Iff.mp (Scale.R.val (Scale.res q3 y) = Scale.R.val (Scale.res q3 x + d)) (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.R.val (Scale.res q3 y)) (Scale.R.val
                                  (Scale.res q3 x) + Scale.R.val d))) (@Tropic.Op.eqSub q6 _ _) (@Iff.mp _ _ (@RTrop.eq q3 _ _) eq)
                                have q65 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q19 17 _ 29 rfl rfl) (Tropic.Step.of_zero _ _ false q64)
                                have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 15)) q63 (Tropic.Pack.spot (Nat.pow 29 17)) q65
                                have q72 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q6 q19 6 y 29 rfl rfl) (@And.left _ _ hy)
                                have q75 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q17 _ q39) (Tropic.Pack.spot (Nat.pow 29 13)) q44
                                have q123 := fun (q1 : ¬AlmostLE q4 x y) => have q51 := (fun (q50 : ¬Tropic.Cmp q6 q4 q8 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
                                  (Classical.byContradiction q51) q11 :); have q54 := (fun (q45 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q15 (x - y))) => have q47 := (Tropic.Lin.ofGood _ _ false q15 true _ _
                                  (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) (Tropic.Op.maxComp q6 (x - y) q16 q45) :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q46 (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 9))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q15 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q16 _
                                  (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (@Tropic.Op.subRow q6 q15 q16))) _ q48 :); (Tropic.Lin.finish q6 q19 false q15 true (Tropic.Pack.spot
                                  (Nat.pow 29 8)) (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) q49 0
                                  (@Tropic.checked q6 q19 _ 29 rfl rfl) q52 :) :); have q55 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                                  (@Tropic.spot_intro q6 q19 12 _ 29 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 13)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q56 :);
                                  have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q42) _ q57 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q72 (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 12))) q56 :); have q82 := (fun (q76 : Tropic.Good q6 true true q17) => have q77 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q6 (x - y) q16) q76 :);
                                  have q78 := (Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q46
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q15 _ (@Tropic.Lin.radd q6 q19 q17 _
                                  (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (@Tropic.Op.subRow q6 q15 q16))) _ q79 :);
                                  (Tropic.Lin.finish q6 q19 false q15 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                                  (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 9))))) q80 0 (@Tropic.checked q6 q19 _ 29 rfl rfl) q52 :) :); have q84 := (fun (q70 : ¬Tropic.Cmp q6 q26 q17 x) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                  (Tropic.spot_intro q6 q19 11 x 29 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q71 _ q73 :); (Tropic.Lin.finish q6 q19 true q17 true
                                  (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12))
                                  (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
                                  (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q74) 0 (@Tropic.checked q6 q19 _ 29 rfl rfl) q82 :) :); have q90 := (fun
                                  (q85 : Tropic.Good q6 false false q17) => have q86 := (Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 13))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q15 _ (@Tropic.Lin.radd q6 q19 q17 _
                                  (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (@Tropic.Op.subRow q6 q15 q16))) _ q87 :);
                                  (Tropic.Lin.finish q6 q19 false q15 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                                  (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 9))))) q88 0 (@Tropic.checked q6 q19 _ 29 rfl rfl) q52 :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q90 :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q6 q19 11 x 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) (@And.right _ _ hx) q91 (@Tropic.Mag.leftMark q6 _ _ q10 q13) :); have q95 := (fun (q69 : ¬Tropic.Cmp q6 q4 x q8) =>
                                  have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 11 x 29 rfl rfl) q69 q11 _ q92 (@Tropic.checked q6 q19 _ 29 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q93) :) :); have q96 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q95) :); have q97 := (@Iff.mp _
                                  (¬Tropic.Cmp q6 q4 q8 q18) (@Iff.refl _) q96 :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl)
                                  (Classical.byContradiction q51) q11 (Tropic.Mag.rootMark q6 q4) :); have q106 := (fun (q101 : ¬Tropic.Cmp q6 q26 q15 q17) => have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                  (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q46 (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 29 9))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q15 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q16 _
                                  (Tropic.spot_intro q6 q19 13 q16 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (@Tropic.Op.subRow q6 q15 q16))) _ q103 :); (Tropic.Lin.finish q6 q19 false q15 true (Tropic.Pack.spot
                                  (Nat.pow 29 8)) (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) q104 0
                                  (@Tropic.checked q6 q19 _ 29 rfl rfl) q52 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q15 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl)
                                  (Classical.byContradiction q106) q52 (Tropic.Mag.twoMark q6 q4) :); have q110 := (fun (q68 : Tropic.Promo q6 true q17 q18) => have q98 := (Tropic.Step.cmp_link _ q26 _ _
                                  (Tropic.Step.promo_cmp _ _ _ _ q68) q90 :); have q100 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 19 q18 29 rfl rfl)
                                  (Tropic.Step.promo_cmp _ _ _ _ q68) q90 (Tropic.Mag.twoMark q6 q4) :); have q108 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q100 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro q6 q19 19 q18 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) q97 q98 _ q108 (@Tropic.checked q6 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :);
                                  have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 19 q18 29 rfl rfl) q110 :); have q115 := (fun (q37 : ¬Tropic.Promo q6 false q17 q14) =>
                                  have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 7 q14 29 rfl rfl) q37 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) q67 (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 19))) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ q58 _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q112) :); (Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot
                                  (Nat.pow 29 9)) (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12))
                                  (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
                                  (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
                                  (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot
                                  (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot
                                  (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19)))))) q113 0
                                  (@Tropic.checked q6 q19 _ 29 rfl rfl) q82 :) :); have q116 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q115) :); have q118 := (fun (q36 : ¬Tropic.Cmp q6 q4 q8 q14) =>
                                  have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 7 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) q36 (Tropic.Step.cmp_link _ q26 _ _ q116 q90) _
                                  (@Tropic.Mag.plus q6 q19 q4 _ q99 _ (@Tropic.Mag.plus q6 q19 q4 _ (@Tropic.Mag.weak q6 q19 q4 q26 q17 _ (Tropic.spot_intro q6 q19 9 q17 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q19 7 q14 29 rfl rfl) q116 q90
                                  (Tropic.Mag.twoMark q6 q4)) _ q107)) (@Tropic.checked q6 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q120 := (fun (q35 : Tropic.Cmp q6 q4 y q8) => @Iff.mp _ (¬Tropic.Cmp q6 q4 q8 q14)
                                  (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) q35) (Classical.byContradiction q118) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) _ _
                                  (Tropic.spot_intro q6 q19 6 y 29 rfl rfl) q120 q11 _ (@Tropic.Mag.weak q6 q19 _ _ y _ (Tropic.spot_intro q6 q19 6 y 29 rfl rfl) q8 _ (Tropic.spot_intro q6 q19 0 q8 29 rfl rfl) (@And.right _ _ hy)
                                  (@Tropic.Step.cmp_z q6 q4 y q8 q120) (@Tropic.Mag.leftMark q6 _ _ q10 q13)) (@Tropic.checked q6 q19 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q121) :)
                                exact Classical.byContradiction q123)
  have k := tide_cost (z.snip_iy hp hx hy l) (z.snip_lunar hp hx.strip hy.strip l a b) comm surj
  rw [(z.free_Vy' hp y).dim,(z.free_Vy' hp x).dim,z.dim_strip hx.strip,z.dim_strip hy.strip,
    eq,mul_add,mul_add] at k
  unfold r at gap; linarith

end Boat
end OAI.NumberTheory.RankCircuits.Square
