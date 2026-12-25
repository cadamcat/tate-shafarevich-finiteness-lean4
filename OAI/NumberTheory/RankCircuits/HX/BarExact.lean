-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj.Sub

/-- Depth after mapping a subspace: colength of the kernel plus suffix,
inside the original subspace. -/
theorem depth_image (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    (f.image U).depth t = U.leak (f.ker ⊔ U.roll t) := by
  rw [← Hom.preimage_image, ← Hom.leak_image,Hom.image_roll,leak,
    inf_eq_right.mpr (roll_le_self ..)]
  rfl

theorem dim_roll_image (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    ((f.image U).roll t).dim = (U.roll t).leak f.ker := by
  rw [← Hom.image_roll,← leak_bot,Hom.leak_image,Hom.preimage_bot]

/-- Intersection of a free subbar with an ambient suffix —
version with two nested subbars of potentially larger (nonfree) object. -/
theorem Free.inf_roll (u : U.Free B m) (v : V.Free B k) (h : U ≤ V) (t : G.R) :
    U ⊓ V.roll t = U.roll t := by
  have e := u.inf_ker (B-t)
  have e' := v.inf_ker (B-t)
  rw [sub_sub_cancel] at e e'
  rw [← e', ← inf_assoc, inf_eq_left.mpr h,e]

set_option maxHeartbeats 4000000 in
/-- Free kernel and free image gives free extension, assuming still killed at B. -/
theorem free_of_ker_image (f : X ⟶ₕ Y) (u : (U ⊓ f.ker).Free B m)
    (v : (f.image U).Free B k) (e : U.roll B = ⊥) :
    U.Free B (m+k) := by
  apply free_of_lower u.nonneg _ e
  · intro t ht tb
    have h := dim_mono (show (U ⊓ f.ker).roll t ≤ U.roll t ⊓ f.ker from
      le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
    rw [u.dim_roll] at h
    have d := v.dim_roll t
    rw [dim_roll_image,leak] at d
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
     let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
     let q6 := Cash.Proof.pre B 1 Cash.Proof.eps
     let q8 := B - max t 0
     let q9 := Cash.Proof.pre (max q8 0) 1 Cash.Proof.eps
     let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q11 := And.right (@Cash.Rules.max_rule (Scale.R G) q4 q8 0)
     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
       (And.left q11)
     have q13 := @Cash.Proof.cLeaf (Scale.R G) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q9)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q17 := @Cash.Proof.normAtom (Scale.R G) q4 (dim (roll U t))
     have q18 := @Cash.Proof.normAtom (Scale.R G) q4 (dim (roll U t ⊓ Hom.ker f))
     let q19 := Cash.Proof.pre (dim (roll U t ⊓ Hom.ker f)) 1 Cash.Proof.eps
     have q20 := @Cash.Proof.cLeaf (Scale.R G) q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q21 := Cash.Proof.pre (dim (roll U t)) 1 Cash.Proof.eps
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     have q24 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.ajs (Scale.R G) q4 q22 q23)
     have q25 := @Cash.Proof.cLeaf (Scale.R G) q4 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := @Cash.Proof.cLeaf (Scale.R G) q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q29 := @Cash.Proof.both (Scale.R G) _ q23 q22 q27 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q30 := Cash.Proof.preR k _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q9)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max q8 0)) (@Cash.Proof.normAtom (Scale.R G) q4 k) q31
     let q33 := Cash.Proof.pre k 1 q9
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     have q35 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q27 q34) q28
     have q36 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q34 q27) q35
     have q37 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q24 q29) q36
     have q38 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 d
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q21) rfl
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q19) (@Eq.refl Bool true)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q33) (@Eq.refl Bool true)
     let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj (Scale.R G) q4 q23 q42)
     have q44 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q23 q42) q22
     have q45 := Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q43 q39 q44)
     have q46 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q46
     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q47 (@Cash.Proof.ajs (Scale.R G) q4 q48 q49)
     have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 tb
     have q52 := @Cash.Proof.cLeaf (Scale.R G) q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q46 q52 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q54 := Cash.Proof.pre m 1 Cash.Proof.eps
     have q55 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q54)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     let q57 := Cash.Proof.pre k 1 Cash.Proof.eps
     have q58 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q57)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     have q60 := Cash.Proof.mulR _ _ _ _ _ _ q56 q59 (@Cash.Proof.aj _ _ _ _)
     have q61 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q54)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
     have q63 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q57)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     have q65 := Cash.Proof.mulR _ _ _ _ _ _ q62 q64 (@Cash.Proof.ajs _ _ _ _)
     let q66 := Cash.Proof.pre t 1 q54
     let q67 := Cash.Proof.pre t 1 q57
     let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
     let q69 := Cash.Proof.pre B 1 q57
     let q70 := Cash.Proof.pre B 1 q54
     let q71 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q69) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
     have q72 := Cash.Proof.mulL _ _ _ _ _ _ q60 q65 (@Cash.Proof.ajs (Scale.R G) q4 q68 q71)
     let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
     have q78 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 m) (@Cash.Proof.normAtom (Scale.R G) q4 k) (@Cash.Proof.aj (Scale.R G) q4 q76 q77)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q58 rfl
     have q81 := Cash.Proof.mulR _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj _ _ _ _)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
     have q84 := Cash.Proof.mulR _ _ _ _ _ _ q82 q83 (@Cash.Proof.ajs _ _ _ _)
     let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     let q86 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q85
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
     let q88 := Cash.Proof.node q87 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70)
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q81 q84 (@Cash.Proof.ajs (Scale.R G) q4 q86 q88)
     have q90 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q50 q78 q89) (Cash.Proof.normNeg _ _ _ q17 q26) (@Cash.Proof.left1 _ _ q88 q86 q28 _ _ (@Cash.Proof.aj _ _ q86 q28) (@Cash.Proof.aj _ _ q88 _))
     have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max q8 0)) (@Cash.Proof.normAtom (Scale.R G) q4 m) q15
     let q93 := Cash.Proof.pre m 1 q9
     have q94 := @Cash.Proof.cLeaf (Scale.R G) q4 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
     have q96 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q92 q94) (@Cash.Proof.aj (Scale.R G) q4 q27 q95)
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 h
     have q99 := @Cash.Proof.right0 (Scale.R G) _ q27 q95 q23 Cash.Proof.z q95 q25 (@Cash.Proof.azl (Scale.R G) q4 q95)
     have q100 := @Cash.Proof.cLeaf (Scale.R G) q4 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @Cash.Proof.cLeaf (Scale.R G) q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q102 q26 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q104 := @Cash.Proof.cLeaf (Scale.R G) q4 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @Cash.Proof.cLeaf (Scale.R G) q4 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q107 := Cash.Proof.both _ _ _ _ _ _ _ q106 q103 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q108 := @Cash.Proof.both (Scale.R G) _ q23 (Cash.Proof.node q71 (Cash.Proof.node q68 q22)) (Cash.Proof.node q27 q95) (Cash.Proof.node q88 (Cash.Proof.node q86 q28)) q95 Cash.Proof.z q95 q99 q107 (@Cash.Proof.azr
       (Scale.R G) q4 q95)
     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q115 := Cash.Proof.pre (max t 0) 1 Cash.Proof.eps
     have q116 := @Cash.Proof.cLeaf (Scale.R G) q4 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max t 0)) q116
     let q118 := Cash.Proof.leaf ⟨0, 1, 0⟩ q115
     have q119 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q117 (@Cash.Proof.aj (Scale.R G) q4 q48 q118)
     have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max q8 0)) q13
     let q121 := Cash.Proof.node q118 q10
     have q122 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q118 q10) (@Cash.Proof.aj (Scale.R G) q4 q48 q121)
     have q124 := fun (q114 : max q8 0 = q8) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q119 q120 q122) q114
     have q127 := fun (q125 : max q8 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q10 q10 (@Cash.Proof.normZero _ _) q120 (@Cash.Proof.azl _ _ q10)) q125
     have q129 := @Cash.Proof.cLeaf (Scale.R G) q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q133 := And.left (@Cash.Rules.max_rule (Scale.R G) q4 t 0)
     have q134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ t _ q49 _ (@Cash.Proof.normAtom (Scale.R G) q4 (max t 0)) q47 (@Cash.Proof.ajs _ _ _ q49)) q133
     let q143 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q144 := @Cash.Proof.cLeaf (Scale.R G) q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q146 := @Cash.Proof.cLeaf (Scale.R G) q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q147 := @Cash.Proof.cLeaf (Scale.R G) q4 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q129 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q149 := Cash.Proof.both _ _ _ _ _ _ _ q146 q148 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q151 := Cash.Proof.node q48 q121
     have q152 := And.left (@Cash.Rules.max_rule (Scale.R G) q4 q8 0)
     have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q8 q113 _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max q8 0)) (@Cash.Proof.normNeg _ _ q8 _ _ q119 (@Cash.Proof.both _ _ q48 q118 _ _ _ _ _ q146 q147
       (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) (@Cash.Proof.right1 _ _ _ _ q113 _ _ (@Cash.Proof.ajs _ _ q113 _) (@Cash.Proof.aj _ _ _ _))) q152
     have q154 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q115)
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q154 rfl
     have q156 := Cash.Proof.preR k _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q115)
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q156 rfl
     let q158 := Cash.Proof.pre m 1 q115
     let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
     let q160 := Cash.Proof.pre k 1 q115
     let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
     have q162 := Cash.Proof.mulR _ _ _ _ _ _ q155 q157 (@Cash.Proof.ajs (Scale.R G) q4 q159 q161)
     have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
     have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
     let q165 := Cash.Proof.node q95 q42
     have q166 := @Cash.Proof.mulR (Scale.R G) _ q76 q77 q10 q95 q42 q165 q163 q164 (@Cash.Proof.aj (Scale.R G) q4 q95 q42)
     let q167 := Cash.Proof.node q161 q159
     have q168 := Cash.Proof.mulL _ _ _ _ _ _ q162 q166 (@Cash.Proof.aj (Scale.R G) q4 q167 q165)
     have q169 := Cash.Proof.mulL _ _ _ _ _ _ q84 q168 (@Cash.Proof.ajs _ _ q88 _)
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q160) (@Eq.refl Bool true)
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q158) (@Eq.refl Bool true)
     let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
     let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     have q175 := Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj (Scale.R G) q4 q173 q174)
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q93) (@Eq.refl Bool true)
     have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q33) rfl
     let q178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
     have q179 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj (Scale.R G) q4 q178 q34)
     let q180 := Cash.Proof.node q173 q174
     let q181 := Cash.Proof.node q178 q34
     have q182 := Cash.Proof.mulL _ _ _ _ _ _ q175 q179 (@Cash.Proof.aj (Scale.R G) q4 q180 q181)
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q69) rfl
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q70) rfl
     have q185 := Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj _ _ _ _)
     let q186 := Cash.Proof.node q180 q181
     have q187 := Cash.Proof.mulL _ _ _ _ _ _ q182 q185 (@Cash.Proof.aj (Scale.R G) q4 q186 q71)
     have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     have q190 := Cash.Proof.mulR _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj _ _ _ _)
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q154 rfl
     have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q156 rfl
     let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
     have q194 := @Cash.Proof.mulR (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q54) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q193 q159 q161 q167 q191 q192 (@Cash.Proof.ajs (Scale.R G) q4 q159 q161)
     have q195 := Cash.Proof.mulL _ _ _ _ _ _ q190 q194 (@Cash.Proof.ajs (Scale.R G) q4 q68 q167)
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q25 (@Cash.Proof.ajs (Scale.R G) q4 q42 q95) (@Cash.Proof.azl (Scale.R G) q4 q165)
     have q198 := Cash.Proof.left1 _ _ _ _ _ q197 (@Cash.Proof.aj (Scale.R G) q4 q167 q165)
     have q199 := @Cash.Proof.right1 (Scale.R G) _ q88 (Cash.Proof.node q86 q28) (Cash.Proof.node q68 q22) Cash.Proof.z q88 q103 (@Cash.Proof.azr (Scale.R G) q4 q88)
     have q200 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q167 q165) q88
     have q202 := @Cash.Proof.cLeaf (Scale.R G) q4 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q203 := @Cash.Proof.cLeaf (Scale.R G) q4 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q204 := @Cash.Proof.both (Scale.R G) _ q173 q174 q161 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q202 q203 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q205 := @Cash.Proof.cLeaf (Scale.R G) q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q206 := @Cash.Proof.both (Scale.R G) _ q178 q34 q95 q42 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q205 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q207 := @Cash.Proof.both (Scale.R G) _ q180 q181 q167 q165 Cash.Proof.z Cash.Proof.z Cash.Proof.z q204 q206 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q208 := @Cash.Proof.both (Scale.R G) _ q186 q71 (Cash.Proof.node q167 q165) q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q207 q106 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q212 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.node q193 q113)
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q61 rfl
     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     have q215 := Cash.Proof.mulR _ _ _ _ _ _ q213 q214 (@Cash.Proof.ajs _ _ _ _)
     have q216 := Cash.Proof.mulL _ _ _ _ _ _ q190 q215 (@Cash.Proof.ajs (Scale.R G) q4 q68 q71)
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q9) rfl
     have q226 := @Cash.Proof.cLeaf (Scale.R G) q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q227 := @Cash.Proof.right1 (Scale.R G) _ q95 q34 q42 Cash.Proof.z q95 q226 (@Cash.Proof.azr (Scale.R G) q4 q95)
     have q228 := @Cash.Proof.both (Scale.R G) _ q23 q42 q27 (Cash.Proof.node q95 q34) Cash.Proof.z q95 q95 q25 q227 (@Cash.Proof.azl (Scale.R G) q4 q95)
     have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q107 (@Cash.Proof.azr (Scale.R G) q4 q95)
     have q236 := @Cash.Proof.cLeaf (Scale.R G) q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q239 := Cash.Proof.node q76 q77
     have q240 := Cash.Proof.both _ _ _ _ _ _ _ q144 q236 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q241 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q54)
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
     have q243 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q57)
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
     have q245 := Cash.Proof.mulL _ _ _ _ _ _ q242 q244 (@Cash.Proof.ajs _ _ _ q87)
     have q246 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q115)
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q246 rfl
     have q248 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q115)
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q248 rfl
     have q250 := @Cash.Proof.mulL (Scale.R G) _ q76 q77 q118 q159 q161 q167 q247 q249 (@Cash.Proof.ajs (Scale.R G) q4 q159 q161)
     have q251 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q9)
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q251 rfl
     have q253 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q9)
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q253 rfl
     have q255 := @Cash.Proof.mulL (Scale.R G) _ q76 q77 q10 q95 q42 q165 q252 q254 (@Cash.Proof.aj (Scale.R G) q4 q95 q42)
     have q256 := Cash.Proof.mulR _ _ _ _ _ _ q250 q255 (@Cash.Proof.aj (Scale.R G) q4 q167 q165)
     have q257 := Cash.Proof.mulR _ _ _ _ _ _ q245 q256 (@Cash.Proof.ajs _ _ q88 _)
     have q284 := @Cash.Proof.left1 (Scale.R G) _ q178 q34 q42 Cash.Proof.z q178 q205 (@Cash.Proof.azr (Scale.R G) q4 q178)
     let q285 := Cash.Proof.node q23 q178
     have q286 := @Cash.Proof.right1 (Scale.R G) _ q23 q42 q181 q178 q285 q284 (@Cash.Proof.aj (Scale.R G) q4 q23 q178)
     have q287 := Cash.Proof.left1 _ _ _ _ _ q286 (@Cash.Proof.aj (Scale.R G) q4 q180 q285)
     have q288 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q180 q285) (Cash.Proof.node q71 q22)
     have q289 := Cash.Proof.both _ _ _ _ _ _ _ q287 (@Cash.Proof.aj (Scale.R G) q4 q71 q22) q288
     have q290 := Cash.Proof.both _ _ _ _ _ _ _ q25 q94 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q291 := @Cash.Proof.left1 (Scale.R G) _ q180 q285 (Cash.Proof.node q27 q95) Cash.Proof.z q180 q290 (@Cash.Proof.azr (Scale.R G) q4 q180)
     have q292 := @Cash.Proof.right1 (Scale.R G) _ q86 q28 q22 Cash.Proof.z q86 q26 (@Cash.Proof.azr (Scale.R G) q4 q86)
     have q293 := @Cash.Proof.both (Scale.R G) _ q71 q22 q88 (Cash.Proof.node q86 q28) Cash.Proof.z q86 q86 q106 q292 (@Cash.Proof.azl (Scale.R G) q4 q86)
     have q294 := Cash.Proof.both _ _ _ _ _ _ _ q291 q293 (@Cash.Proof.aj (Scale.R G) q4 q180 q86)
     have q296 := @Cash.Proof.cLeaf (Scale.R G) q4 q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q297 := @Cash.Proof.cLeaf (Scale.R G) q4 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q298 := Cash.Proof.both _ _ _ _ _ _ _ q296 q297 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q299 := Cash.Proof.both _ _ _ _ _ _ _ q298 q102 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q307 := @Cash.Proof.right1 (Scale.R G) _ q87 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) Cash.Proof.z q87 q105 (@Cash.Proof.azr (Scale.R G) q4 q87)
     have q308 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q85 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) Cash.Proof.z q85 q100 (@Cash.Proof.azl (Scale.R G) q4 q85)
     have q309 := Cash.Proof.right0 _ _ _ _ _ q308 (@Cash.Proof.aj (Scale.R G) q4 q85 q28)
     have q310 := @Cash.Proof.aj (Scale.R G) q4 q87 (Cash.Proof.node q85 q28)
     let q324 := Cash.Proof.node q5 q118
     have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
     have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     have q327 := @Cash.Proof.mulR (Scale.R G) _ q76 q77 q193 q174 q173 q180 q325 q326 (@Cash.Proof.ajs (Scale.R G) q4 q174 q173)
     have q328 := Cash.Proof.mulR _ _ _ _ _ _ q15 q31 (@Cash.Proof.aj (Scale.R G) q4 q178 q34)
     have q329 := @Cash.Proof.mulL (Scale.R G) _ q193 q113 q239 q180 q181 q186 q327 q328 (@Cash.Proof.aj (Scale.R G) q4 q180 q181)
     have q330 := @Cash.Proof.mulL (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.node q193 q113) q239 q71 q186 (Cash.Proof.node q186 q71) q65 q329 (@Cash.Proof.ajs (Scale.R G) q4 q71 q186)
     have q331 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q180 q181 _ q285 _ (@Cash.Proof.left1 _ _ q23 q42 q181 q178 q285 (@Cash.Proof.right1 _ _ q178 q34 q42 _ q178 q226 (@Cash.Proof.azr (Scale.R G) q4 q178)) (@Cash.Proof.aj
       (Scale.R G) q4 q23 q178)) (@Cash.Proof.aj (Scale.R G) q4 q180 q285)) (@Cash.Proof.ajs (Scale.R G) q4 q22 q71) q288
     have q338 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q117 (@Cash.Proof.aj (Scale.R G) q4 q5 q118)
     have q340 := fun (q337 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q338 q337
     have q342 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) q117 (@Cash.Proof.azl (Scale.R G) q4 q118)
     have q344 := fun (q341 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q342 q341
     have q345 := And.right (@Cash.Rules.max_rule (Scale.R G) q4 t 0)
     have q350 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q351 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q350 (@Cash.Proof.azr (Scale.R G) q4 q5)
     have q352 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q351 ht
     have q353 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q354 := Cash.Proof.left0 _ _ _ _ _ q353 (@Cash.Proof.azl (Scale.R G) q4 q193)
     have q356 := fun (q336 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q49 q193)) => have q348 := (fun (q346 : Cash.Proof.Holds Cash.Proof.Kind.eq q324) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q324 _ _ q346 q336
       (@Cash.Proof.both _ _ q5 q118 q49 q193 _ _ _ q46 q147 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) :); have q349 := (Or.resolve_left (Or.imp q340 q344 (And.right q345)) q348 :);
       have q355 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q349 (Cash.Proof.hadd _ _ _ _ _ q336 q352 q354) q147 :); (Cash.Proof.hfalse q355 :)
     have q359 := @Cash.Proof.cLeaf (Scale.R G) q4 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q360 := @Cash.Proof.cLeaf (Scale.R G) q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q361 := Cash.Proof.both _ _ _ _ _ _ _ q359 q360 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q365 := fun (q1 : ¬(B - t) * (m + k) ≤ dim (roll U t)) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q1) :); have q98 := (Cash.Proof.hadd _ _ _ _ _ q91 q97 (@Cash.Proof.ajs _ _ _ _) :);
       have q140 := (fun (q2 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))) => have q73 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q2 q51 q53) q72 :); have q111 := (fun
       (q7 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => have q16 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q12 q7 q13) q15 :); have q74 := (Cash.Proof.hadd _ _ _ _ _ q73 (@Cash.Proof.heqMul _ _ _ _ q34
       (Cash.Proof.heq _ _ q12 q7 q13) q31) (@Cash.Proof.ajs _ _ _ q34) :); have q75 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q45 q74 (@Cash.Proof.both _ _ _ q22 q34 _ q23 _ _ (@Cash.Proof.left1 _ _ q23 q42 q34 _ q23
       (@Cash.Proof.cLeaf _ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q23)) (@Cash.Proof.right1 _ _ q71 q68 q22 _ _ (@Cash.Proof.ajs _ _ q22 q68) (@Cash.Proof.aj _ _ q71 _)) (@Cash.Proof.aj _ _ q23 _)) :);
       have q109 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q75 q98 q108 :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q109 q94 :); (Cash.Proof.hfalse q110 :) :);
       have q135 := (Cash.Proof.hadd _ _ _ _ _ q2 q134 (@Cash.Proof.right0 _ _ q49 _ _ _ _ (@Cash.Proof.left0 _ _ q5 _ q49 _ _ q46 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q138 := (fun
       (q112 : Cash.Proof.Holds Cash.Proof.Kind.gt q113) => have q131 := (fun (q128 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q128 q112 q129) :); have q132 := (Or.resolve_right
       (Or.imp q124 q127 (And.right q11)) q131 :); have q136 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q135 q112 (@Cash.Proof.left1 _ _ _ _ q113 _ _ (@Cash.Proof.aj _ _ _ q113) (@Cash.Proof.aj _ _ _ _)) :);
       have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q132 q136 (@Cash.Proof.both _ _ q48 q121 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q6 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both _ _ q118 q10 _ q113 _ _ _
       (@Cash.Proof.cLeaf _ _ q115 _ _ (@Eq.refl Bool true)) q129 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q137 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _
       (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q111 q138 :) :); have q358 := (fun (q322 : Cash.Proof.Holds Cash.Proof.Kind.gt q239) => have q332 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45
       (Cash.Proof.hmul _ _ _ _ _ q153 q322 q330) q331 :); have q333 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q332 (@Cash.Proof.hadd _ _ _ _ _ _ _ q97 q91 (@Cash.Proof.aj _ _ _ _)) q294 :); have q335 := (fun
       (q323 : Cash.Proof.Holds Cash.Proof.Kind.ge q324) => have q334 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q324 q239 _ (@Cash.Proof.heq _ _ q324 _ q323 q134
       (@Cash.Proof.both _ _ q5 q118 q49 q193 _ _ _ q46 q147 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) (@Cash.Proof.mulL _ _ q5 q118 q239 q68 q167 _ q60 q162 (@Cash.Proof.ajs (Scale.R G) q4 q68 q167))) q333 q299 :);
       (Cash.Proof.hfalse q334 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ q5 q118 q49 q193 _ _ _ q46 q147 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) q335 q356 :) :); have q363 := (fun
       (q141 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q49 q48)) => have q321 := (fun (q142 : Cash.Proof.Holds Cash.Proof.Kind.ge q143) => have q196 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q134 q142 q195) q45 (@Cash.Proof.both _ _ q167 q68 _ q22 _ _ _ (@Cash.Proof.aj _ _ q167 _) (@Cash.Proof.aj _ _ q68 q22) (@Cash.Proof.aj _ _ _ _)) :);
       have q201 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q196 q98 (Cash.Proof.both _ _ _ _ _ _ _ q198 q199 q200) :); have q210 := (fun (q150 : Cash.Proof.Holds Cash.Proof.Kind.ge q151) =>
       have q170 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q150 q153 q149) q169 :); have q209 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q170 q187) q201 q208 :); (Cash.Proof.hfalse q209 :) :);
       have q217 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q141 q142 q216) q45 (@Cash.Proof.right1 _ _ _ q22 _ _ _ (@Cash.Proof.left1 _ _ q71 q68 q22 _ _ (@Cash.Proof.aj _ _ q68 q22)
       (@Cash.Proof.aj _ _ q71 _)) (@Cash.Proof.aj _ _ _ _)) :); have q234 := (fun (q145 : Cash.Proof.Holds Cash.Proof.Kind.ge q76) => have q232 := (fun (q211 : Cash.Proof.Holds Cash.Proof.Kind.gt q212) => have q220 := (fun
       (q218 : Cash.Proof.Holds Cash.Proof.Kind.eq q151) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q218 q211 q149) :); have q221 := (Or.resolve_left (Or.imp q124 q127 (And.right q11)) q220 :); have q223 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heqMul _ _ _ q221 q222) q31 :); have q224 := (Cash.Proof.hadd _ _ _ _ _ q223 q91 (@Cash.Proof.aj _ _ q34 _) :); have q225 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q224 q97 (@Cash.Proof.left0 _ _ q34 _ _ _ _
       (@Cash.Proof.right1 _ _ q27 q95 q34 _ _ (@Cash.Proof.ajs _ _ q34 q95) (@Cash.Proof.aj _ _ q27 _)) (@Cash.Proof.aj _ _ _ _)) :); have q230 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q217 q225 q229 :);
       have q231 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q145 q15) q230 q94 :); (Cash.Proof.hfalse q231 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q149) q210 q232 :) :);
       have q260 := (fun (q238 : Cash.Proof.Holds Cash.Proof.Kind.ge q239) => have q258 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q238 q142 q240) q257 :); have q259 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.heqMul _ _ _ q258 q187) q201 q208 :); (Cash.Proof.hfalse q259 :) :); have q276 := (fun (q237 : Cash.Proof.Holds Cash.Proof.Kind.ge q77) => have q274 := (fun (q261 : Cash.Proof.Holds Cash.Proof.Kind.gt q143) =>
       have q263 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul _ _ _ _ _ q143 _ q141 q261 q216) q45 (@Cash.Proof.right1 _ _ _ q22 _ _ _ (@Cash.Proof.left1 _ _ q71 q68 q22 _ _ (@Cash.Proof.aj _ _ q68 q22)
       (@Cash.Proof.aj _ _ q71 _)) (@Cash.Proof.aj _ _ _ _)) :); have q272 := (fun (q262 : Cash.Proof.Holds Cash.Proof.Kind.gt q212) => have q266 := (fun (q264 : Cash.Proof.Holds Cash.Proof.Kind.eq q151) => Cash.Proof.hfalse
       (Cash.Proof.hadd _ _ _ _ _ q264 q262 q149) :); have q267 := (Or.resolve_left (Or.imp q124 q127 (And.right q11)) q266 :); have q268 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q267 q222) q15 :);
       have q269 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q268 q98 (@Cash.Proof.right0 _ _ _ _ q178 q27 _ (@Cash.Proof.right1 _ _ q27 q95 q178 _ q27 q94 (@Cash.Proof.azr _ _ q27)) (@Cash.Proof.aj _ _ q27 _)) :);
       have q270 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q263 q269 (@Cash.Proof.both _ _ _ _ q27 _ q42 _ q42 (@Cash.Proof.left0 _ _ q23 q42 q27 _ q42 q25 (@Cash.Proof.azl _ _ q42)) q107 (@Cash.Proof.azr _ _ q42)) :);
       have q271 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q12 q237 q31) q270 q205 :); (Cash.Proof.hfalse q271 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q149) q210 q272 :) :); (Or.elim
       (@Cash.Proof.branchWeak _ _ _ q143 (@Cash.Proof.both _ _ q76 q77 _ _ _ _ _ q144 q236 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) q260 q274 :) :); have q301 := (fun (q278 : Cash.Proof.Holds Cash.Proof.Kind.gt q113) =>
       have q281 := (fun (q279 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q279 q278 q129) :); have q282 := (Or.resolve_right (Or.imp q124 q127 (And.right q11)) q281 :);
       have q283 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q282 q169) q187 :); have q295 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q283 q45 q289) q98 q294 :);
       have q300 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q134 q142 q195) q295 q299 :); (Cash.Proof.hfalse q300 :) :); have q319 := (fun (q235 : Cash.Proof.Holds Cash.Proof.Kind.gt
       (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)) => have q311 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul _ _ _ _ _ _ _ q141 q235 (@Cash.Proof.mulL _ _ q49 q48 _ _ _ _ q188 q213 (@Cash.Proof.ajs _ _ _ _))) q91
       (Cash.Proof.both _ _ _ _ _ _ _ q307 q309 q310) :); have q312 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q311 q97 (@Cash.Proof.ajs _ _ _ _) :); have q317 := (fun (q277 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q57)) => have q305 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 (@Cash.Proof.hmul _ _ _ _ _ _ _ q141 q277 (@Cash.Proof.mulL _ _ q49 q48 _ _ _ _ q189 q214 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.left1 _ _ _ q22 _ _ _
       (@Cash.Proof.right1 _ _ _ _ q22 _ _ (@Cash.Proof.ajs _ _ q22 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q315 := (fun (q302 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => have q303 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heq _ _ q12 q302 q13) q15 :); have q304 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q12 q302 q13) q31 :); have q306 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q304 q305 (@Cash.Proof.right0 _ _ _ _ q34 q23 _
       (@Cash.Proof.right1 _ _ q23 q42 q34 _ q23 q205 (@Cash.Proof.azr _ _ q23)) (@Cash.Proof.aj _ _ q23 _)) :); have q313 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q306 q312
       (@Cash.Proof.both _ _ q23 _ _ _ q95 _ q95 q99 (@Cash.Proof.both _ _ _ _ q87 _ _ _ _ q104 (@Cash.Proof.both _ _ _ q22 q85 q28 _ _ _ q101 q26 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))
       (@Cash.Proof.azr (Scale.R G) q4 q95)) :); have q314 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q303 q313 q94 :); (Cash.Proof.hfalse q314 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q13) q301 q315 :) :); (Or.elim
       (Cash.Proof.branchWeak _ _ q236) q276 q317 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q144) q234 q319 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q361) q321 q358 :) :);
       (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) q140 q363 :)
     exact Classical.byContradiction q365)
  · rw [mul_add, ← u.dim, ← v.dim, f.dim_inf_ker_add_image]

/-- Free middle and free kernel gives free image. -/
theorem Free.image (u : U.Free B m) (f : X ⟶ₕ Y) (v : (U ⊓ f.ker).Free B k) :
    (f.image U).Free B (m-k) where
  nonneg := u.nonneg
  dim_roll t := by
    have e : (U ⊓ f.ker).roll t = U.roll t ⊓ f.ker := by
      rw [← v.inf_roll u inf_le_left,inf_comm U,inf_assoc,
        inf_eq_right.mpr (roll_le_self ..),inf_comm]
    rw [dim_roll_image,leak,← e, v.dim_roll,u.dim_roll]
    ring

/-- Free middle and free image implies suffix saturation in kernel. -/
theorem Free.roll_inf_ker (u : U.Free B m) (f : X ⟶ₕ Y)
    (w : (f.image U).Free B k) (t : G.R) :
    U.roll t ⊓ f.ker = (U ⊓ f.ker).roll t := by
  apply le_antisymm _ (le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
  intro s x hx'
  obtain ⟨rx,kx⟩ := mem_inf.mp hx'
  obtain ⟨x,hx,rfl⟩ := mem_roll.mp rx
  have e : f x ∈ₕ f.image (U ⊓ X.rollKer t) := by
    rw [u.inf_ker,f.image_roll, ← w.inf_ker,mem_inf]
    exact ⟨f.mem_image_of_mem hx, by rwa [mem_rollKer, ← Hom.apply_roll, ← Hom.mem_ker]⟩
  obtain ⟨y,hy,g⟩ := Hom.mem_image.mp e
  obtain ⟨hy,hk⟩ := mem_inf.mp hy
  exact mem_roll.mpr ⟨x-y, mem_inf.mpr ⟨U.sub_mem hx hy,by simp [g]⟩,
    by simp [mem_rollKer.mp hk]⟩

/-- Free middle and free image gives free kernel. -/
theorem Free.kernel (u : U.Free B m) (f : X ⟶ₕ Y) (w : (f.image U).Free B k) :
    (U ⊓ f.ker).Free B (m-k) where
  nonneg := u.nonneg
  dim_roll t := by
    have e := dim_roll_image f U t
    rw [w.dim_roll,leak,u.dim_roll,u.roll_inf_ker _ w] at e
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Sub.dim (Sub.roll (U ⊓ Hom.ker f) t)
     let q3 := max (B - max t 0) 0
     let q4 := q3 * (m - k)
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
     have q7 := @Cash.Proof.epsL (Scale.R G) q6 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q7) rfl
     have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q3) (@Cash.Proof.normAtom (Scale.R G) q6 m) q8
     let q10 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf (Scale.R G) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q2) q11
     let q13 := Cash.Proof.pre q3 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q16 := Cash.Proof.normSub _ _ _ _ _ q9 q12 (@Cash.Proof.aj (Scale.R G) q6 q14 q15)
     have q17 := @Cash.Proof.epsL (Scale.R G) q6 (Cash.Proof.pre k 1 Cash.Proof.eps)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q17) rfl
     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q3) (@Cash.Proof.normAtom (Scale.R G) q6 k) q18
     let q20 := Cash.Proof.pre q3 1 (Cash.Proof.pre k 1 Cash.Proof.eps)
     have q21 := @Cash.Proof.cLeaf (Scale.R G) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.left1 _ _ q14 q15 _ _ _ (@Cash.Proof.ajs _ _ q15 _) (@Cash.Proof.aj _ _ q14 _))
     have q23 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 e
     have q25 := @Cash.Proof.cLeaf (Scale.R G) q6 (Cash.Proof.pre k 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 k) q25
     have q27 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k 1 Cash.Proof.eps))
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 m) q26 q27
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q17) rfl
     let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     have q31 := Cash.Proof.mulR _ _ _ _ _ _ q8 q29 (@Cash.Proof.aj (Scale.R G) q6 q14 q30)
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q3) q28 q31
     have q33 := Cash.Proof.normSub _ _ _ _ _ q32 q12 (@Cash.Proof.left1 _ _ q14 q30 q15 _ _ (@Cash.Proof.aj _ _ q30 q15) (@Cash.Proof.aj _ _ q14 _))
     have q34 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q33 q24
     have q36 := @Cash.Proof.cLeaf (Scale.R G) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := @Cash.Proof.cLeaf (Scale.R G) q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     have q39 := @Cash.Proof.both (Scale.R G) _ q14 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q38 Cash.Proof.z Cash.Proof.z Cash.Proof.z q36 q37 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q41 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.node q38 q40)
     have q42 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q6 q40 q38) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q2) (Cash.Proof.normNeg _ _ _ q32 q39) q42
     have q44 := fun (q35 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ q43 q35
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q13) (@Eq.refl Bool true)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q20) (@Eq.refl Bool true)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q10) (@Eq.refl Bool true)
     have q49 := @Cash.Proof.mulL (Scale.R G) _ q30 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 q40 (Cash.Proof.node q38 q40) q47 q48 (@Cash.Proof.aj (Scale.R G) q6 q38 q40)
     have q50 := Cash.Proof.heqMul _ _ _ q23 (Cash.Proof.mulL _ _ _ _ _ _ q46 q49 q41)
     have q52 := fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q14 (Cash.Proof.node q30 q15))) => have q51 := (Cash.Proof.hadd _ _ _ _ _ q45 q50 (@Cash.Proof.both _ _ q14 _ _ _ _ _ _ q36
       (@Cash.Proof.both _ _ q30 q15 q38 q40 _ _ _ q37 (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q51 :)
     have q55 := fun (q1 : ¬q2 = q4) => have q53 := (Or.resolve_left (Or.imp q34 q44 (Cash.Proof.neCases _ _ _ q1)) q52 :); have q54 := (Cash.Proof.hadd _ _ _ _ _ q23 q53 (@Cash.Proof.both _ _ q14 _ _ _ _ _ _ q36
       (@Cash.Proof.both _ _ q30 q15 q38 q40 _ _ _ q37 (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
     exact Classical.byContradiction q55)

theorem free_image_iff {f : X ⟶ₕ Y} (h : f.Injective) :
    (f.image U).Free B m ↔ U.Free B m := by
  have eq (t : G.R) : ((f.image U).roll t).dim = (U.roll t).dim := by
    rw [← f.image_roll,h.dim_image]
  constructor <;> intro e <;> refine ⟨e.nonneg,fun t => ?_⟩
  · rw [← eq,e.dim_roll]
  · rw [eq,e.dim_roll]

theorem free_obj : U.obj.Free B m ↔ U.Free B m := by
  rw [Obj.Free, ← free_image_iff U.inc_injective, Hom.image_top,inc_range]

theorem depth_obj (U : X.Sub) (t : G.R) : U.obj.depth t = U.depth t := by
  rw [Obj.depth, ← U.inc_injective.dim_image, Hom.image_rollIm,inc_range,dim_obj]; rfl

theorem depth_quo (U : X.Sub) (t : G.R) :
    U.quo.depth t = (⊤ : X.Sub).leak (U ⊔ X.rollIm t) := by
  have := depth_image U.proj ⊤ t
  rwa [Hom.image_top,U.proj_surjective.range,proj_ker] at this

theorem Free.quo (u : U.Free B m) (h : X.Free B k) : U.quo.Free B (k-m) := by
  have := h.image U.proj (k:=m) (by simpa)
  rwa [Hom.image_top,U.proj_surjective.range] at this

set_option maxHeartbeats 4000000 in
theorem Free.mass_eq (u : U.Free B m) (h : U.dim = B * k) : U.Free B k := by
  apply free_of_interval u.nonneg
  intro t t0 tb
  rw [u.dim_roll]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := B - max t 0
   let q3 := max q2 0
   let q4 := q3 * m
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   let q8 := Cash.Proof.pre k 1 Cash.Proof.eps
   have q9 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q8)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q8)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q13 := Cash.Proof.mulL _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs _ _ _ _)
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ B t _ _ _ (@Cash.Proof.normAtom _ _ B) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R G) q7 k) q13
   let q15 := Cash.Proof.pre m 1 Cash.Proof.eps
   have q16 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q3) (@Cash.Proof.normAtom (Scale.R G) q7 m) q17
   let q19 := Cash.Proof.pre q3 1 q15
   have q20 := @Cash.Proof.cLeaf (Scale.R G) q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q22 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 ((B - t) * k)) => Cash.Proof.certify _ _ _ _ q21 q5
   let q24 := Cash.Proof.pre t 1 q8
   have q25 := @Cash.Proof.cLeaf (Scale.R G) q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q26 := Cash.Proof.pre B 1 q8
   have q27 := @Cash.Proof.cLeaf (Scale.R G) q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.both _ _ _ _ _ _ _ q25 q27 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q32 := Cash.Proof.node q29 q30
   have q33 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q29 q30) (@Cash.Proof.aj (Scale.R G) q7 q31 q32)
   have q34 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q14 q28) q33
   have q35 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt ((B - t) * k) q4) => Cash.Proof.certify _ _ _ _ q34 q23
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q40 := @Cash.Proof.cLeaf (Scale.R G) q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf (Scale.R G) q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q45 := And.right (@Cash.Rules.max_rule (Scale.R G) q7 q2 0)
   have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z))
     (@Cash.Proof.azr _ _ _)) (And.left q45)
   let q47 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q48 := @Cash.Proof.cLeaf (Scale.R G) q7 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 t) q48
   let q50 := Cash.Proof.pre B 1 Cash.Proof.eps
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q52 := @Cash.Proof.aj (Scale.R G) q7 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 B) q49 q52
   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 tb
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.ajs (Scale.R G) q7 q30 q31)
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q65 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q64
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q24) rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q26) rfl
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@Cash.Proof.aj (Scale.R G) q7 q31 q30)
   have q71 := @Cash.Proof.cLeaf (Scale.R G) q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @Cash.Proof.cLeaf (Scale.R G) q7 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q77 := Cash.Proof.node q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   let q79 := Cash.Proof.pre (max t 0) 1 Cash.Proof.eps
   have q80 := @Cash.Proof.cLeaf (Scale.R G) q7 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (max t 0)) q80
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 t) q81 (@Cash.Proof.ajs (Scale.R G) q7 q64 q82)
   have q85 := fun (q78 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q83 q78
   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) q81 (@Cash.Proof.azl (Scale.R G) q7 q82)
   have q89 := fun (q86 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q86
   have q90 := And.right (@Cash.Rules.max_rule (Scale.R G) q7 t 0)
   let q92 := Cash.Proof.node q82 q64
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q79) rfl
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q47) rfl
   have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj _ _ _ _)
   let q96 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   have q97 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q96)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
   have q99 := Cash.Proof.preR (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q79)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   let q101 := Cash.Proof.pre (Sub.dim U) 1 q79
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   let q103 := Cash.Proof.pre t 1 q96
   let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q100 q98 (@Cash.Proof.ajs (Scale.R G) q7 q102 q104)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q103) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q101) (@Eq.refl Bool true)
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   have q111 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj (Scale.R G) q7 q109 q110)
   have q112 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q24)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   have q114 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R G) q7 q8)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   have q116 := Cash.Proof.mulR _ _ _ _ _ _ q113 q115 (@Cash.Proof.aj _ _ _ _)
   have q117 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q50)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q117) rfl
   have q119 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R G) q7 q8)
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ q118 q120 (@Cash.Proof.aj _ _ _ _)
   have q122 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q47)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q122) rfl
   have q124 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q8)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q124) rfl
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q123 q125 (@Cash.Proof.aj _ _ _ _)
   have q127 := Cash.Proof.mulR _ _ _ _ _ _ q121 q126 (@Cash.Proof.ajs _ _ _ _)
   let q128 := Cash.Proof.pre B 1 q24
   have q129 := @Cash.Proof.aLeaf (Scale.R G) q7 q128 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q130 := Cash.Proof.pre m 1 q47
   let q131 := Cash.Proof.pre q3 1 q130
   let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   let q133 := Cash.Proof.leaf ⟨0, 2, 0⟩ q128
   have q134 := Cash.Proof.right1 _ _ _ _ _ q129 (@Cash.Proof.aj (Scale.R G) q7 q132 q133)
   let q135 := Cash.Proof.pre t 2 q8
   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
   let q137 := Cash.Proof.pre m 1 q50
   let q138 := Cash.Proof.pre q3 1 q137
   let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q138
   let q140 := Cash.Proof.node q139 q136
   let q141 := Cash.Proof.pre B 2 q8
   let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   have q143 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q136 q139) (@Cash.Proof.aj (Scale.R G) q7 q140 q142)
   have q144 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q132 q133) (Cash.Proof.node q140 q142)
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ q116 q127 (Cash.Proof.both _ _ _ _ _ _ _ q134 q143 q144)
   have q146 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q147 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 t) q146 (@Cash.Proof.azr (Scale.R G) q7 q64)
   have q148 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q147 t0
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q122) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q124) rfl
   let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   have q154 := Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@Cash.Proof.aj (Scale.R G) q7 q152 q153)
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q135
   let q156 := Cash.Proof.node q152 q153
   have q157 := Cash.Proof.mulL _ _ _ _ _ _ q149 q154 (@Cash.Proof.ajs (Scale.R G) q7 q155 q156)
   have q158 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 B) (@Cash.Proof.normAtom (Scale.R G) q7 k) q10
   have q159 := @Cash.Proof.cLeaf (Scale.R G) q7 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (Sub.dim U)) q159
   have q161 := @Cash.Proof.ajs (Scale.R G) q7 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q96)
   have q162 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q158 q160 q161) h
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q96) rfl
   have q164 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q96) q30
   have q165 := Cash.Proof.heqMul _ _ _ q162 (Cash.Proof.mulL _ _ _ _ _ _ q163 q68 q164)
   have q166 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q96)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
   have q168 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q96)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q168 rfl
   have q170 := Cash.Proof.mulR _ _ _ _ _ _ q167 q169 (@Cash.Proof.aj _ _ _ q104)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q119 rfl
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q124) rfl
   have q173 := Cash.Proof.mulR _ _ _ _ _ _ q171 q172 (@Cash.Proof.ajs _ _ _ q153)
   let q174 := Cash.Proof.pre B 1 q96
   let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q174
   let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q177 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q153 q175) (Cash.Proof.node q104 q176)
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q175 q153) (@Cash.Proof.aj (Scale.R G) q7 q104 q176) q177
   have q179 := Cash.Proof.heqMul _ _ _ q165 (Cash.Proof.mulL _ _ _ _ _ _ q170 q173 q178)
   have q180 := @Cash.Proof.aLeaf (Scale.R G) q7 q128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q181 := Cash.Proof.leaf ⟨2, 0, 0⟩ q128
   have q182 := Cash.Proof.right0 _ _ _ _ _ q180 (@Cash.Proof.aj (Scale.R G) q7 q181 q175)
   let q183 := Cash.Proof.node q181 q175
   have q184 := Cash.Proof.left1 _ _ _ _ _ q182 (@Cash.Proof.aj (Scale.R G) q7 q152 q183)
   let q185 := Cash.Proof.node q104 q155
   have q186 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q155 q104) (@Cash.Proof.aj (Scale.R G) q7 q185 q176)
   have q187 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q152 q183) (Cash.Proof.node q185 q176)
   have q189 := @Cash.Proof.cLeaf (Scale.R G) q7 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf (Scale.R G) q7 q128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q191 := @Cash.Proof.right0 (Scale.R G) _ q181 q175 q133 Cash.Proof.z q175 q190 (@Cash.Proof.azl (Scale.R G) q7 q175)
   have q192 := @Cash.Proof.both (Scale.R G) _ q132 q133 q152 q183 Cash.Proof.z q175 q175 q189 q191 (@Cash.Proof.azl (Scale.R G) q7 q175)
   have q193 := @Cash.Proof.cLeaf (Scale.R G) q7 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := @Cash.Proof.cLeaf (Scale.R G) q7 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q195 := Cash.Proof.node q104 q139
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q139 q104) q194 (@Cash.Proof.azr (Scale.R G) q7 q195)
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ q196 q193 (@Cash.Proof.azr (Scale.R G) q7 q195)
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q192 q197 (@Cash.Proof.aj (Scale.R G) q7 q175 q195)
   have q200 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q50)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 rfl
   have q202 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 B) (@Cash.Proof.normAtom (Scale.R G) q7 m) q201
   have q203 := Cash.Proof.normSub _ _ _ _ _ q202 q160 (@Cash.Proof.aj _ _ _ _)
   have q204 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q203 (dim u)
   have q205 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q137)
   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
   have q207 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q96)
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q207 rfl
   let q209 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
   let q210 := Cash.Proof.pre q3 1 q96
   let q211 := Cash.Proof.leaf ⟨0, 1, 0⟩ q210
   have q212 := Cash.Proof.mulL _ _ _ _ _ _ q206 q208 (@Cash.Proof.aj (Scale.R G) q7 q209 q211)
   have q213 := Cash.Proof.right1 _ _ _ _ _ q48 (@Cash.Proof.azr (Scale.R G) q7 q51)
   have q215 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 B) q81 (@Cash.Proof.aj (Scale.R G) q7 q51 q82)
   have q216 := @Cash.Proof.cLeaf (Scale.R G) q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := @Cash.Proof.cLeaf (Scale.R G) q7 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q216 q217 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q219 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ q219
   let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q222 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.node q221 q220)
   have q223 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q220 q221) q222
   have q224 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q3) (Cash.Proof.normNeg _ _ _ q215 q218) q223
   have q225 := And.left (@Cash.Rules.max_rule (Scale.R G) q7 q2 0)
   have q226 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q224 q225
   have q227 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q7 Cash.Proof.eps)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q227) rfl
   have q229 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q79)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q229) (@Eq.refl Bool true)
   have q231 := Cash.Proof.mulR _ _ _ _ _ _ q230 q206 (@Cash.Proof.ajs _ _ _ q209)
   have q232 := Cash.Proof.mulR _ _ _ _ _ _ q228 q231 (@Cash.Proof.aj _ _ _ _)
   have q234 := Cash.Proof.preL (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q79)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q234 rfl
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q229) rfl
   let q237 := Cash.Proof.pre m 1 (Cash.Proof.pre B 1 q79)
   let q238 := Cash.Proof.leaf ⟨0, 1, 0⟩ q237
   have q239 := Cash.Proof.mulL _ _ _ _ _ _ q236 q235 (@Cash.Proof.aj (Scale.R G) q7 q238 q102)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q205 rfl
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q207 rfl
   let q242 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@Cash.Proof.aj (Scale.R G) q7 q139 q242)
   let q244 := Cash.Proof.node q238 q102
   let q245 := Cash.Proof.node q139 q242
   have q246 := Cash.Proof.mulR _ _ _ _ _ _ q239 q243 (@Cash.Proof.ajs (Scale.R G) q7 q244 q245)
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q227) rfl
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q166 rfl
   have q249 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.ajs _ _ _ _)
   let q250 := Cash.Proof.leaf ⟨0, 1, 0⟩ q174
   let q251 := Cash.Proof.pre m 1 (Cash.Proof.pre B 2 Cash.Proof.eps)
   let q252 := Cash.Proof.leaf ⟨1, 0, 0⟩ q251
   let q253 := Cash.Proof.node q250 q252
   have q254 := @Cash.Proof.aj (Scale.R G) q7 q253 (Cash.Proof.node q245 q244)
   have q255 := Cash.Proof.heqMul _ _ _ q204 (Cash.Proof.mulR _ _ _ _ _ _ q249 q246 q254)
   have q256 := @Cash.Proof.cLeaf (Scale.R G) q7 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q257 := Cash.Proof.leaf ⟨0, 1, 0⟩ q251
   have q258 := @Cash.Proof.right1 (Scale.R G) _ q250 q252 q257 Cash.Proof.z q250 q256 (@Cash.Proof.azr (Scale.R G) q7 q250)
   have q259 := @Cash.Proof.cLeaf (Scale.R G) q7 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q260 := @Cash.Proof.right0 (Scale.R G) _ q139 q242 q209 Cash.Proof.z q242 q259 (@Cash.Proof.azl (Scale.R G) q7 q242)
   have q261 := @Cash.Proof.cLeaf (Scale.R G) q7 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q262 := Cash.Proof.leaf ⟨1, 0, 0⟩ q237
   have q263 := @Cash.Proof.right0 (Scale.R G) _ q238 q102 q262 Cash.Proof.z q102 q261 (@Cash.Proof.azl (Scale.R G) q7 q102)
   have q264 := Cash.Proof.both _ _ _ _ _ _ _ q260 q263 (@Cash.Proof.aj (Scale.R G) q7 q242 q102)
   have q265 := @Cash.Proof.aj (Scale.R G) q7 q250 (Cash.Proof.node q242 q102)
   have q267 := @Cash.Proof.cLeaf (Scale.R G) q7 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q268 := @Cash.Proof.left1 (Scale.R G) _ q209 q211 q242 Cash.Proof.z q209 q267 (@Cash.Proof.azr (Scale.R G) q7 q209)
   let q269 := Cash.Proof.node q209 q211
   have q270 := @Cash.Proof.right0 (Scale.R G) _ q242 q102 q269 q209 (Cash.Proof.node q209 q102) q268 (@Cash.Proof.aj (Scale.R G) q7 q209 q102)
   have q271 := @Cash.Proof.aj (Scale.R G) q7 q250 (Cash.Proof.node q209 q102)
   have q273 := @Cash.Proof.cLeaf (Scale.R G) q7 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q274 := @Cash.Proof.cLeaf (Scale.R G) q7 q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @Cash.Proof.left1 (Scale.R G) _ q104 q139 q209 Cash.Proof.z q104 q274 (@Cash.Proof.azr (Scale.R G) q7 q104)
   have q276 := @Cash.Proof.right0 (Scale.R G) _ q209 q102 q195 q104 (Cash.Proof.node q104 q102) q275 (@Cash.Proof.aj (Scale.R G) q7 q104 q102)
   have q277 := @Cash.Proof.azl (Scale.R G) q7 (Cash.Proof.node q104 q102)
   have q279 := @Cash.Proof.cLeaf (Scale.R G) q7 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := @Cash.Proof.cLeaf (Scale.R G) q7 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q281 := Cash.Proof.both _ _ _ _ _ _ _ q279 q280 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q285 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q79)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
   let q288 := Cash.Proof.pre m 1 q79
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q288) (@Eq.refl Bool true)
   have q290 := Cash.Proof.hadd _ _ _ _ _ q165 q204 (@Cash.Proof.left0 _ _ _ q30 _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q159 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ q30))
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   let q292 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
   let q293 := Cash.Proof.node q292 q31
   have q294 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q292 q31) (@Cash.Proof.aj (Scale.R G) q7 q293 q30)
   have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
   have q297 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q79)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
   have q299 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q15)
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q299 rfl
   let q301 := Cash.Proof.leaf ⟨1, 0, 0⟩ q288
   have q302 := Cash.Proof.mulR _ _ _ _ _ _ q298 q300 (@Cash.Proof.aj (Scale.R G) q7 q301 q29)
   have q303 := Cash.Proof.mulR _ _ _ _ _ _ q296 q302 (@Cash.Proof.aj _ _ _ _)
   let q304 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
   have q305 := @Cash.Proof.cLeaf (Scale.R G) q7 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q306 := @Cash.Proof.right1 (Scale.R G) _ q301 q29 q38 Cash.Proof.z q301 q305 (@Cash.Proof.azr (Scale.R G) q7 q301)
   have q307 := @Cash.Proof.left0 (Scale.R G) _ q38 q39 (Cash.Proof.node q301 q29) q301 (Cash.Proof.node q301 q39) q306 (@Cash.Proof.aj (Scale.R G) q7 q301 q39)
   let q308 := Cash.Proof.node q304 q37
   have q309 := @Cash.Proof.aj (Scale.R G) q7 q308 (Cash.Proof.node q301 q39)
   have q310 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q37 q304) q307 q309
   have q313 := @Cash.Proof.cLeaf (Scale.R G) q7 q288 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q324 := Cash.Proof.leaf ⟨0, 1, 0⟩ q219
   have q325 := @Cash.Proof.cLeaf (Scale.R G) q7 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   have q333 := And.left (@Cash.Rules.max_rule (Scale.R G) q7 t 0)
   have q334 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ t q221 _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (max t 0)) q49 (@Cash.Proof.aj _ _ q221 _)) q333
   have q335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q229) rfl
   have q336 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q47)
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q336) rfl
   let q338 := Cash.Proof.pre m 1 (Cash.Proof.pre B 1 q47)
   let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ q338
   have q340 := Cash.Proof.mulR _ _ _ _ _ _ q335 q337 (@Cash.Proof.ajs (Scale.R G) q7 q238 q339)
   have q342 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q24)
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q342 rfl
   have q344 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R G) q7 q15)
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q344 rfl
   have q346 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q26)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q346 rfl
   let q348 := Cash.Proof.pre q3 2 q15
   let q349 := Cash.Proof.leaf ⟨0, 1, 0⟩ q348
   let q350 := Cash.Proof.pre q3 1 q26
   let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ q350
   have q352 := Cash.Proof.mulL _ _ _ _ _ _ q345 q347 (@Cash.Proof.aj (Scale.R G) q7 q349 q351)
   let q353 := Cash.Proof.pre q3 1 q24
   let q354 := Cash.Proof.leaf ⟨0, 1, 0⟩ q353
   have q355 := @Cash.Proof.ajs (Scale.R G) q7 q354 (Cash.Proof.node q349 q351)
   have q359 := fun (q357 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q324 _ q215 (@Cash.Proof.normNeg _ _ q3 q220 q324 (@Cash.Proof.normAtom (Scale.R G) q7 q3) q325)
     (@Cash.Proof.left1 _ _ q51 q82 q324 _ _ (@Cash.Proof.aj _ _ q82 q324) (@Cash.Proof.aj _ _ q51 _))) q357
   have q361 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q3) q325
   have q362 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) q361 (@Cash.Proof.azl (Scale.R G) q7 q324)
   have q364 := fun (q360 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q362 q360
   have q366 := @Cash.Proof.cLeaf (Scale.R G) q7 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q370 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q96)
   have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   have q373 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q96)
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q373 rfl
   have q375 := @Cash.Proof.mulL (Scale.R G) _ q82 q324 (Cash.Proof.leaf ⟨1, 0, 0⟩ q96) q110 q211 (Cash.Proof.node q211 q110) q372 q374 (@Cash.Proof.ajs (Scale.R G) q7 q110 q211)
   have q376 := @Cash.Proof.aj (Scale.R G) q7 q175 (Cash.Proof.node q211 q110)
   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q174) rfl
   have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q210) (@Eq.refl Bool true)
   have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q101) rfl
   have q381 := @Cash.Proof.mulL (Scale.R G) _ q211 q110 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q242 q102 (Cash.Proof.node q242 q102) q379 q380 (@Cash.Proof.aj (Scale.R G) q7 q242 q102)
   have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q336) rfl
   have q385 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q168 rfl
   have q386 := Cash.Proof.mulL _ _ _ _ _ _ q384 q385 (@Cash.Proof.ajs _ _ _ q109)
   let q387 := Cash.Proof.leaf ⟨0, 1, 0⟩ q338
   have q388 := @Cash.Proof.aj (Scale.R G) q7 q253 (Cash.Proof.node q109 q387)
   have q389 := Cash.Proof.heqMul _ _ _ q204 (Cash.Proof.mulR _ _ _ _ _ _ q249 q386 q388)
   have q391 := @Cash.Proof.right0 (Scale.R G) _ q250 q252 q175 Cash.Proof.z q252 q273 (@Cash.Proof.azl (Scale.R G) q7 q252)
   have q392 := @Cash.Proof.both (Scale.R G) _ q153 q175 q153 q253 q181 q252 (Cash.Proof.node q181 q252) q180 q391 (@Cash.Proof.aj (Scale.R G) q7 q181 q252)
   have q393 := @Cash.Proof.aj (Scale.R G) q7 q152 (Cash.Proof.node q181 q252)
   have q394 := @Cash.Proof.cLeaf (Scale.R G) q7 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q395 := @Cash.Proof.right0 (Scale.R G) _ q109 q387 q104 Cash.Proof.z q387 q394 (@Cash.Proof.azl (Scale.R G) q7 q387)
   have q396 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.node q109 q387) q155 q104 q387 (Cash.Proof.node q387 q155) q395 (@Cash.Proof.aj (Scale.R G) q7 q387 q155)
   have q397 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q387 q155) q176
   have q398 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q392 q393) (Cash.Proof.left0 _ _ _ _ _ q396 q397) (@Cash.Proof.aj _ _ _ _)
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q138) (@Eq.refl Bool true)
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q210) rfl
   have q402 := @Cash.Proof.mulL (Scale.R G) _ q139 q242 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q209 q211 q269 q400 q401 (@Cash.Proof.aj (Scale.R G) q7 q209 q211)
   have q403 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q237) (@Eq.refl Bool true)
   let q404 := Cash.Proof.node q262 q110
   have q405 := @Cash.Proof.mulL (Scale.R G) _ q238 q102 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q262 q110 q404 q403 q108 (@Cash.Proof.aj (Scale.R G) q7 q262 q110)
   have q406 := Cash.Proof.mulL _ _ _ _ _ _ q402 q405 (@Cash.Proof.aj (Scale.R G) q7 q269 q404)
   have q407 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q174) rfl
   have q408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q251) rfl
   have q409 := Cash.Proof.mulL _ _ _ _ _ _ q407 q408 (@Cash.Proof.aj (Scale.R G) q7 q175 q257)
   let q410 := Cash.Proof.node q175 q257
   have q411 := @Cash.Proof.aj (Scale.R G) q7 q410 (Cash.Proof.node q269 q404)
   have q412 := Cash.Proof.heqMul _ _ _ q255 (Cash.Proof.mulL _ _ _ _ _ _ q409 q406 q411)
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL _ _ t q8 q79 _ 1 (@Cash.Proof.preL _ _ k _ q79 q79 1 (@Cash.Proof.epsL (Scale.R G) q7 q79))) rfl
   let q414 := Cash.Proof.pre k 1 q79
   let q415 := Cash.Proof.pre t 1 q414
   let q416 := Cash.Proof.leaf ⟨0, 1, 0⟩ q415
   have q417 := Cash.Proof.mulR _ _ _ _ _ _ q413 q115 (@Cash.Proof.aj (Scale.R G) q7 q416 q136)
   have q418 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q79)
   have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q418) rfl
   let q420 := Cash.Proof.pre B 1 q414
   let q421 := Cash.Proof.leaf ⟨1, 0, 0⟩ q420
   let q422 := Cash.Proof.leaf ⟨0, 1, 0⟩ q128
   have q423 := Cash.Proof.mulR _ _ _ _ _ _ q419 q125 (@Cash.Proof.ajs (Scale.R G) q7 q421 q422)
   have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q297) rfl
   let q425 := Cash.Proof.pre q3 1 q288
   let q426 := Cash.Proof.leaf ⟨0, 1, 0⟩ q425
   have q427 := Cash.Proof.mulR _ _ _ _ _ _ q424 q123 (@Cash.Proof.aj (Scale.R G) q7 q426 q132)
   let q428 := Cash.Proof.node q426 q132
   have q429 := @Cash.Proof.aj (Scale.R G) q7 q428 (Cash.Proof.node q422 q421)
   have q430 := Cash.Proof.mulL _ _ _ _ _ _ q417 (Cash.Proof.mulL _ _ _ _ _ _ q427 q423 q429) (@Cash.Proof.ajs _ _ _ _)
   let q431 := Cash.Proof.node q421 q410
   have q432 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q410 q421) (@Cash.Proof.aj (Scale.R G) q7 q422 q431)
   let q433 := Cash.Proof.node q422 q431
   have q434 := Cash.Proof.right1 _ _ _ _ _ q432 (@Cash.Proof.aj (Scale.R G) q7 q428 q433)
   let q435 := Cash.Proof.node q416 q269
   let q436 := Cash.Proof.node q404 q136
   have q437 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q269 q416) (@Cash.Proof.aj (Scale.R G) q7 q404 q136) (@Cash.Proof.aj (Scale.R G) q7 q435 q436)
   have q438 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q428 q433) (Cash.Proof.node q435 q436)
   have q440 := @Cash.Proof.cLeaf (Scale.R G) q7 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q441 := @Cash.Proof.right1 (Scale.R G) _ q426 q132 q152 Cash.Proof.z q426 q440 (@Cash.Proof.azr (Scale.R G) q7 q426)
   have q442 := @Cash.Proof.aLeaf (Scale.R G) q7 q128 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q443 := @Cash.Proof.cLeaf (Scale.R G) q7 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q444 := @Cash.Proof.right1 (Scale.R G) _ q175 q257 q252 Cash.Proof.z q175 q443 (@Cash.Proof.azr (Scale.R G) q7 q175)
   let q445 := Cash.Proof.node q421 q175
   have q446 := @Cash.Proof.right1 (Scale.R G) _ q421 q410 q252 q175 q445 q444 (@Cash.Proof.aj (Scale.R G) q7 q421 q175)
   have q447 := Cash.Proof.both _ _ _ _ _ _ _ q442 q446 (@Cash.Proof.aj (Scale.R G) q7 q153 q445)
   have q448 := @Cash.Proof.aj (Scale.R G) q7 q426 (Cash.Proof.node q153 q445)
   have q449 := @Cash.Proof.cLeaf (Scale.R G) q7 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q450 := @Cash.Proof.right1 (Scale.R G) _ q404 q136 q155 Cash.Proof.z q404 q449 (@Cash.Proof.azr (Scale.R G) q7 q404)
   let q451 := Cash.Proof.node q211 q387
   have q452 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q387 q211) (@Cash.Proof.aj (Scale.R G) q7 q209 q451)
   let q453 := Cash.Proof.node q209 q451
   have q454 := Cash.Proof.right1 _ _ _ _ _ q452 (@Cash.Proof.aj (Scale.R G) q7 q416 q453)
   let q455 := Cash.Proof.node q416 q453
   have q456 := Cash.Proof.both _ _ _ _ _ _ _ q454 q450 (@Cash.Proof.aj (Scale.R G) q7 q455 q404)
   have q457 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q455 q404) q176
   have q458 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q441 q447 q448) (Cash.Proof.left0 _ _ _ _ _ q456 q457) (@Cash.Proof.aj _ _ _ _)
   have q460 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q24)
   have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q460 rfl
   have q462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q200) rfl
   have q463 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q7 q8)
   have q464 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q463 rfl
   let q465 := Cash.Proof.node q209 q176
   have q466 := @Cash.Proof.mulR (Scale.R G) _ q29 q30 q51 q209 q176 q465 q462 q464 (@Cash.Proof.aj (Scale.R G) q7 q209 q176)
   have q467 := Cash.Proof.mulR _ _ _ _ _ _ q461 q466 (@Cash.Proof.aj (Scale.R G) q7 q153 q465)
   have q468 := Cash.Proof.preR k _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q79)
   have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q468) rfl
   have q470 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q24)
   have q471 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q470 rfl
   have q472 := @Cash.Proof.mulL (Scale.R G) _ q82 q324 q31 q416 q354 (Cash.Proof.node q416 q354) q469 q471 (@Cash.Proof.aj (Scale.R G) q7 q416 q354)
   have q473 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR B _ _ _ 1 q468) rfl
   have q474 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q26)
   have q475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q474 rfl
   have q476 := @Cash.Proof.mulL (Scale.R G) _ q82 q324 q30 q421 q351 (Cash.Proof.node q351 q421) q473 q475 (@Cash.Proof.ajs (Scale.R G) q7 q421 q351)
   have q477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q285) rfl
   have q478 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q7 q15)
   have q479 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q478 rfl
   let q480 := Cash.Proof.node q426 q349
   have q481 := @Cash.Proof.mulL (Scale.R G) _ q82 q324 q29 q426 q349 q480 q477 q479 (@Cash.Proof.aj (Scale.R G) q7 q426 q349)
   have q482 := @Cash.Proof.aj (Scale.R G) q7 q480 (Cash.Proof.node q351 q421)
   have q483 := Cash.Proof.mulR _ _ _ _ _ _ q472 (Cash.Proof.mulR _ _ _ _ _ _ q481 q476 q482) (@Cash.Proof.ajs _ _ _ _)
   let q484 := Cash.Proof.node q351 q153
   have q485 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q153 q351) (@Cash.Proof.aj (Scale.R G) q7 q484 q421)
   let q486 := Cash.Proof.node q484 q421
   have q487 := Cash.Proof.right1 _ _ _ _ _ q485 (@Cash.Proof.aj (Scale.R G) q7 q480 q486)
   let q488 := Cash.Proof.node q416 q209
   have q489 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q209 q416) (@Cash.Proof.aj (Scale.R G) q7 q488 q354)
   let q490 := Cash.Proof.node q488 q354
   have q491 := Cash.Proof.left0 _ _ _ _ _ q489 (@Cash.Proof.aj (Scale.R G) q7 q490 q176)
   have q492 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q480 q486) (Cash.Proof.node q490 q176)
   have q493 := Cash.Proof.mulL _ _ _ _ _ _ q467 q483 (Cash.Proof.both _ _ _ _ _ _ _ q487 q491 q492)
   have q494 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q420) (@Eq.refl Bool true)
   have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q350) (@Eq.refl Bool true)
   have q496 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q128) rfl
   let q497 := Cash.Proof.leaf ⟨0, 1, 0⟩ q350
   have q498 := Cash.Proof.mulL _ _ _ _ _ _ q495 q496 (@Cash.Proof.aj (Scale.R G) q7 q497 q422)
   let q499 := Cash.Proof.node q497 q422
   let q500 := Cash.Proof.leaf ⟨0, 1, 0⟩ q420
   have q501 := Cash.Proof.mulL _ _ _ _ _ _ q498 q494 (@Cash.Proof.aj (Scale.R G) q7 q499 q500)
   have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q425) (@Eq.refl Bool true)
   have q503 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q348) (@Eq.refl Bool true)
   let q504 := Cash.Proof.leaf ⟨1, 0, 0⟩ q425
   let q505 := Cash.Proof.leaf ⟨1, 0, 0⟩ q348
   have q506 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.aj (Scale.R G) q7 q504 q505)
   have q507 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q504 q505) (Cash.Proof.node q499 q500)
   have q508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q353) (@Eq.refl Bool true)
   have q509 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q415) (@Eq.refl Bool true)
   have q510 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q138) rfl
   let q511 := Cash.Proof.leaf ⟨1, 0, 0⟩ q415
   have q512 := Cash.Proof.mulL _ _ _ _ _ _ q509 q510 (@Cash.Proof.aj (Scale.R G) q7 q511 q139)
   let q513 := Cash.Proof.leaf ⟨1, 0, 0⟩ q353
   have q514 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q511 q139) q513
   have q515 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q141) rfl
   have q516 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q512 q508 q514) q515 (@Cash.Proof.aj _ _ _ q142)
   have q517 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q506 q501 q507) q516 (@Cash.Proof.aj _ _ _ _)
   have q519 := @Cash.Proof.cLeaf (Scale.R G) q7 q425 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q520 := @Cash.Proof.right0 (Scale.R G) _ q504 q505 q426 Cash.Proof.z q505 q519 (@Cash.Proof.azl (Scale.R G) q7 q505)
   have q521 := @Cash.Proof.cLeaf (Scale.R G) q7 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q522 := @Cash.Proof.right1 (Scale.R G) _ q497 q422 q153 Cash.Proof.z q497 q521 (@Cash.Proof.azr (Scale.R G) q7 q497)
   have q523 := @Cash.Proof.cLeaf (Scale.R G) q7 q420 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q524 := @Cash.Proof.left0 (Scale.R G) _ q421 q175 q500 Cash.Proof.z q175 q523 (@Cash.Proof.azl (Scale.R G) q7 q175)
   have q525 := @Cash.Proof.both (Scale.R G) _ q153 q445 q499 q500 q497 q175 (Cash.Proof.node q497 q175) q522 q524 (@Cash.Proof.aj (Scale.R G) q7 q497 q175)
   have q526 := @Cash.Proof.aj (Scale.R G) q7 q505 (Cash.Proof.node q497 q175)
   have q527 := @Cash.Proof.cLeaf (Scale.R G) q7 q415 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q528 := @Cash.Proof.left0 (Scale.R G) _ q209 q451 q139 Cash.Proof.z q451 q259 (@Cash.Proof.azl (Scale.R G) q7 q451)
   have q529 := @Cash.Proof.both (Scale.R G) _ q416 q453 q511 q139 Cash.Proof.z q451 q451 q527 q528 (@Cash.Proof.azl (Scale.R G) q7 q451)
   have q530 := @Cash.Proof.aj (Scale.R G) q7 q451 (Cash.Proof.node q404 q513)
   have q531 := Cash.Proof.both _ _ _ _ _ _ _ q529 (@Cash.Proof.aj (Scale.R G) q7 q404 q513) q530
   have q532 := @Cash.Proof.cLeaf (Scale.R G) q7 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q533 := Cash.Proof.both _ _ _ _ _ _ _ q531 q532 (@Cash.Proof.azr _ _ _)
   have q534 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q520 q525 q526) q533 (@Cash.Proof.aj _ _ _ _)
   have q536 := @Cash.Proof.cLeaf (Scale.R G) q7 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q537 := @Cash.Proof.right0 (Scale.R G) _ q211 q387 q242 Cash.Proof.z q387 q536 (@Cash.Proof.azl (Scale.R G) q7 q387)
   have q538 := @Cash.Proof.cLeaf (Scale.R G) q7 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q539 := @Cash.Proof.right1 (Scale.R G) _ q262 q110 q102 Cash.Proof.z q262 q538 (@Cash.Proof.azr (Scale.R G) q7 q262)
   have q540 := @Cash.Proof.cLeaf (Scale.R G) q7 q353 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q541 := @Cash.Proof.both (Scale.R G) _ q102 q354 q404 q513 q262 Cash.Proof.z q262 q539 q540 (@Cash.Proof.azr (Scale.R G) q7 q262)
   have q542 := @Cash.Proof.both (Scale.R G) _ q242 (Cash.Proof.node q102 q354) q451 (Cash.Proof.node q404 q513) q387 q262 (Cash.Proof.node q387 q262) q537 q541 (@Cash.Proof.aj (Scale.R G) q7 q387 q262)
   have q543 := @Cash.Proof.cLeaf (Scale.R G) q7 q348 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q544 := @Cash.Proof.cLeaf (Scale.R G) q7 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q545 := @Cash.Proof.cLeaf (Scale.R G) q7 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q546 := @Cash.Proof.both (Scale.R G) _ q351 q250 q497 q175 Cash.Proof.z Cash.Proof.z Cash.Proof.z q544 q545 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q547 := @Cash.Proof.both (Scale.R G) _ q349 (Cash.Proof.node q351 q250) q505 (Cash.Proof.node q497 q175) Cash.Proof.z Cash.Proof.z Cash.Proof.z q543 q546 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q548 := @Cash.Proof.azl (Scale.R G) q7 (Cash.Proof.node q387 q262)
   have q550 := @Cash.Proof.cLeaf (Scale.R G) q7 q338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q551 := @Cash.Proof.cLeaf (Scale.R G) q7 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q552 := Cash.Proof.both _ _ _ _ _ _ _ q550 q551 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q561 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl (Scale.R G) q7 q39)
   have q563 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.azr (Scale.R G) q7 q292)
   have q565 := @Cash.Proof.cLeaf (Scale.R G) q7 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q569 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q570 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
   have q571 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q8)
   have q572 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q571 rfl
   let q573 := Cash.Proof.leaf ⟨1, 0, 0⟩ q414
   let q574 := Cash.Proof.pre q3 1 q8
   let q575 := Cash.Proof.leaf ⟨1, 0, 0⟩ q574
   have q576 := Cash.Proof.mulL _ _ _ _ _ _ q570 q572 (@Cash.Proof.aj (Scale.R G) q7 q573 q575)
   let q577 := Cash.Proof.node q573 q575
   have q578 := Cash.Proof.mulL _ _ _ _ _ _ q569 q576 (@Cash.Proof.ajs (Scale.R G) q7 q30 q577)
   have q583 := Cash.Proof.mulR _ _ _ _ _ _ q201 q55 (@Cash.Proof.aj (Scale.R G) q7 q292 q30)
   have q584 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q468 rfl
   have q585 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q571 rfl
   have q586 := @Cash.Proof.mulL (Scale.R G) _ q82 q324 q44 q573 q575 q577 q584 q585 (@Cash.Proof.aj (Scale.R G) q7 q573 q575)
   have q587 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q285 rfl
   have q588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   let q589 := Cash.Proof.leaf ⟨0, 1, 0⟩ q288
   have q590 := Cash.Proof.mulL _ _ _ _ _ _ q587 q588 (@Cash.Proof.aj (Scale.R G) q7 q589 q38)
   let q591 := Cash.Proof.node q589 q38
   have q592 := Cash.Proof.mulR _ _ _ _ _ _ q590 q586 (@Cash.Proof.ajs (Scale.R G) q7 q591 q577)
   let q593 := Cash.Proof.node q292 q573
   have q594 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q292 q573) (@Cash.Proof.aj (Scale.R G) q7 q593 q575)
   let q595 := Cash.Proof.node q593 q575
   have q596 := @Cash.Proof.aj (Scale.R G) q7 q595 (Cash.Proof.node q591 q30)
   have q597 := Cash.Proof.both _ _ _ _ _ _ _ q594 (@Cash.Proof.ajs (Scale.R G) q7 q30 q591) q596
   have q599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q574) (@Eq.refl Bool true)
   have q600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q137) rfl
   have q601 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q414) (@Eq.refl Bool true)
   let q602 := Cash.Proof.leaf ⟨0, 1, 0⟩ q414
   have q603 := Cash.Proof.mulL _ _ _ _ _ _ q600 q601 (@Cash.Proof.aj (Scale.R G) q7 q304 q602)
   let q604 := Cash.Proof.node q304 q602
   let q605 := Cash.Proof.leaf ⟨0, 1, 0⟩ q574
   have q606 := Cash.Proof.mulL _ _ _ _ _ _ q603 q599 (@Cash.Proof.aj (Scale.R G) q7 q604 q605)
   have q607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q26) rfl
   have q608 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q288) rfl
   have q609 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q19) rfl
   have q610 := @Cash.Proof.mulL (Scale.R G) _ q589 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q301 q29 (Cash.Proof.node q301 q29) q608 q609 (@Cash.Proof.aj (Scale.R G) q7 q301 q29)
   have q611 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q301 q29) q39
   have q612 := Cash.Proof.mulL _ _ _ _ _ _ q606 (Cash.Proof.mulL _ _ _ _ _ _ q610 q607 q611) (@Cash.Proof.aj _ _ _ _)
   let q613 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   let q614 := Cash.Proof.node q613 q29
   have q615 := Cash.Proof.both _ _ _ _ _ _ _ q313 (@Cash.Proof.aj (Scale.R G) q7 q613 q29) (@Cash.Proof.azl (Scale.R G) q7 q614)
   have q616 := Cash.Proof.right0 _ _ _ _ _ q615 (@Cash.Proof.aj (Scale.R G) q7 q614 q39)
   have q617 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q604 q605) (Cash.Proof.node q614 q39)
   have q618 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q297 rfl
   have q619 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q122 rfl
   have q620 := @Cash.Proof.mulR (Scale.R G) _ q221 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q589 q613 (Cash.Proof.node q589 q613) q618 q619 (@Cash.Proof.aj (Scale.R G) q7 q589 q613)
   have q622 := @Cash.Proof.right1 (Scale.R G) _ q614 q39 q30 Cash.Proof.z q614 q72 (@Cash.Proof.azr (Scale.R G) q7 q614)
   have q623 := @Cash.Proof.cLeaf (Scale.R G) q7 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q624 := @Cash.Proof.right0 (Scale.R G) _ q304 q602 q292 Cash.Proof.z q602 q623 (@Cash.Proof.azl (Scale.R G) q7 q602)
   let q625 := Cash.Proof.node q602 q605
   have q626 := @Cash.Proof.right0 (Scale.R G) _ q604 q605 q292 q602 q625 q624 (@Cash.Proof.aj (Scale.R G) q7 q602 q605)
   have q627 := Cash.Proof.both _ _ _ _ _ _ _ q626 q622 (@Cash.Proof.aj (Scale.R G) q7 q625 q614)
   have q629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   have q630 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q38
   let q631 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q38
   have q632 := Cash.Proof.right0 _ _ _ _ _ q630 (@Cash.Proof.aj (Scale.R G) q7 q631 q39)
   have q633 := @Cash.Proof.aj (Scale.R G) q7 q37 (Cash.Proof.node q631 q39)
   have q636 := @Cash.Proof.cLeaf (Scale.R G) q7 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q637 := Cash.Proof.both _ _ _ _ _ _ _ q636 q20 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q638 := Cash.Proof.right0 _ _ _ _ _ q637 (@Cash.Proof.azl (Scale.R G) q7 q39)
   have q639 := @Cash.Proof.left1 (Scale.R G) _ q625 q614 (Cash.Proof.node q631 q39) q39 (Cash.Proof.node q625 q39) q638 (@Cash.Proof.aj (Scale.R G) q7 q625 q39)
   have q641 := @Cash.Proof.cLeaf (Scale.R G) q7 q414 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q642 := @Cash.Proof.cLeaf (Scale.R G) q7 q574 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q643 := Cash.Proof.both _ _ _ _ _ _ _ q641 q642 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q644 := Cash.Proof.both _ _ _ _ _ _ _ q643 q72 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q652 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q37 (Cash.Proof.node q38 q39))) => have q188 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q36 q148 q157) q179
     (Cash.Proof.both _ _ _ _ _ _ _ q184 q186 q187) :); have q320 := (fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) => have q60 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.ge q44) =>
     have q58 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q43 q57) q36 (@Cash.Proof.both _ _ q31 q30 q37 _ _ q38 q38 (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) (@Cash.Proof.right1 _ _ q38 q39 q30 _ q38
     (@Cash.Proof.cLeaf _ _ q26 _ _ rfl) (@Cash.Proof.azr _ _ q38)) (@Cash.Proof.azl _ _ q38)) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q46 q41 q17) q58 q20 :);
     (Cash.Proof.hfalse q59 :) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q46 q41 q17) q36 (@Cash.Proof.right1 _ _ q37 _ q29 q39 _ (@Cash.Proof.right0 _ _ q38 q39 q29 _ q39 q20
     (@Cash.Proof.azl _ _ q39)) (@Cash.Proof.aj _ _ q37 q39)) :); have q75 := (fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge q65) => have q66 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heq _ _ _ q65 q54 q63
     (@Cash.Proof.both _ _ q51 _ _ q64 _ _ _ (@Cash.Proof.cLeaf _ _ q50 _ _ rfl) (@Cash.Proof.cLeaf _ _ q47 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z))) q13 :); have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q66 q69) q70 q73 :); (Cash.Proof.hfalse q74 :) :); have q214 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q148 q54 q213) q41 q201 :);
     have q233 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q214 q226 q232 :); have q266 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q233 q255 (Cash.Proof.both _ _ _ _ _ _ _ q258 q264 q265) :);
     have q272 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q204 q212) q266 (Cash.Proof.right1 _ _ _ _ _ q270 q271) :); have q311 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36
     (Cash.Proof.hmul _ _ _ _ _ q41 q226 q303) q310 :); have q319 := (fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.gt q62) => have q295 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q290
     (Cash.Proof.hmul _ _ _ _ _ q148 q61 q291) q294 :); have q312 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q295 q311 (@Cash.Proof.both _ _ q293 q30 q308 _ _ q301 q301 (@Cash.Proof.both _ _ q292 q31 q304 q37 _ _ _
     (@Cash.Proof.cLeaf _ _ q137 _ _ (@Eq.refl Bool true)) q71 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)) (@Cash.Proof.right1 _ _ q301 q39 q30 _ q301 q72 (@Cash.Proof.azr (Scale.R G) q7 q301)) (@Cash.Proof.azl _ _ q301)) :);
     have q315 := (fun (q284 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) => have q287 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q284 q93) q286 :); have q314 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q287 q289) q312 q313 :); (Cash.Proof.hfalse q314 :) :); have q317 := (fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.gt q77) => have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q36 q76 q145) q188 q198 :); have q278 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q199 q272 (Cash.Proof.both _ _ _ _ _ _ _ q273 q276 q277) :); have q283 := (fun
     (q91 : Cash.Proof.Holds Cash.Proof.Kind.eq q92) => have q106 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q91 q95) q105 :); have q282 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q106 q111) q278 q281 :); (Cash.Proof.hfalse q282 :) :); (Or.elim (Or.imp q85 q89 (And.right q90)) q283 q315 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ q51 _ _ _ _
     (@Cash.Proof.cLeaf _ _ q50 _ _ rfl) q48 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z))) q75 q317 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q42) q60 q319 :) :); have q390 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q36 q148 q157) q389 (@Cash.Proof.both _ _ q156 q155 q253 _ _ _ _ (@Cash.Proof.left1 _ _ q152 q153 q253 _ _ (@Cash.Proof.aj _ _ q153 q253) (@Cash.Proof.aj _ _ q152 _)) (@Cash.Proof.ajs _ _ q155 _)
     (@Cash.Proof.aj _ _ _ _)) :); have q399 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q179 q390 q398 :); have q439 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q412 (Cash.Proof.hmul _ _ _ _ _ q36 q334 q430)
     (Cash.Proof.both _ _ _ _ _ _ _ q434 q437 q438) :); have q459 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q399 q439 q458 :); have q650 := (fun (q321 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q15)) => have q332 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q148 q54 q213) q321 q331 :); have q341 := (@Cash.Proof.hmul (Scale.R G) _ Cash.Proof.Kind.ge Cash.Proof.Kind.ge q304
     (Cash.Proof.node q221 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)) (Cash.Proof.node q339 q238) q332 q334 q340 :); have q554 := (fun (q330 : Cash.Proof.Holds Cash.Proof.Kind.gt q220) => have q356 := (Cash.Proof.hmul _ _ _ _ _ q36 q330
     (Cash.Proof.mulL _ _ _ _ _ _ q343 q352 q355) :); have q368 := (fun (q365 : Cash.Proof.Holds Cash.Proof.Kind.eq q324) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q365 q330 q366) :); have q369 := (Or.resolve_right (Or.imp q359 q364
     (And.right q45)) q368 :); have q377 := (Cash.Proof.heqMul _ _ _ q369 (Cash.Proof.mulL _ _ _ _ _ _ q371 q375 q376) :); have q382 := (Cash.Proof.heqMul _ _ _ q377 (Cash.Proof.mulL _ _ _ _ _ _ q378 q381 q265) :);
     have q383 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q356 q382 (@Cash.Proof.both _ _ _ q354 q250 _ _ _ _ (@Cash.Proof.left1 _ _ q349 q351 q250 _ _ (@Cash.Proof.aj _ _ q351 q250) (@Cash.Proof.aj _ _ q349 _))
     (@Cash.Proof.right1 _ _ q242 q102 q354 _ _ (@Cash.Proof.ajs _ _ q354 q102) (@Cash.Proof.aj _ _ q242 _)) (@Cash.Proof.aj _ _ _ _)) :); have q518 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q369 q493) q517 :);
     have q535 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q459 q518 q534 :); have q549 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q383 q535 (Cash.Proof.both _ _ _ _ _ _ _ q547 q542 q548) :);
     have q553 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q341 q549 q552 :); (Cash.Proof.hfalse q553 :) :); have q556 := (fun (q322 : Cash.Proof.Holds Cash.Proof.Kind.ge q44) => have q329 := (fun
     (q323 : Cash.Proof.Holds Cash.Proof.Kind.ge q324) => have q326 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q46 q323 q325) q17 :); have q327 := (Cash.Proof.hadd _ _ _ _ _ q326 q36 (@Cash.Proof.right1 _ _ q37 _ q29 q39 _
     (@Cash.Proof.right0 _ _ q38 q39 q29 _ q39 q20 (@Cash.Proof.azl _ _ q39)) (@Cash.Proof.aj _ _ q37 q39)) :); have q328 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.hmul _ _ _ _ q77 q44 _ q54 q322 q57) q327 q73 :); (Cash.Proof.hfalse q328 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q366) q329 q554 :) :); have q634 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q321 q148 q629) q36 (Cash.Proof.right1 _ _ _ _ _ q632 q633) :); have q648 := (fun (q557 : Cash.Proof.Holds Cash.Proof.Kind.gt q62) => have q567 := (fun (q558 : Cash.Proof.Holds Cash.Proof.Kind.ge q324) =>
     have q559 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q46 q558 q325) q17 :); have q560 := (Cash.Proof.hadd _ _ _ _ _ q559 q36 (@Cash.Proof.right1 _ _ q37 _ q29 q39 _ (@Cash.Proof.right0 _ _ q38 q39 q29 _ q39 q20
     (@Cash.Proof.azl _ _ q39)) (@Cash.Proof.aj _ _ q37 q39)) :); have q562 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q560 (Cash.Proof.hmul _ _ _ _ _ q148 q557 q291) q561 :);
     have q564 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q290 q562 q563 :); have q566 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q332 q564 q565 :); (Cash.Proof.hfalse q566 :) :);
     have q635 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q634 (Cash.Proof.hmul _ _ _ _ _ q148 q557 q291) (@Cash.Proof.left0 _ _ q37 _ q31 _ _ q25 (@Cash.Proof.azl _ _ _)) :); have q646 := (fun
     (q568 : Cash.Proof.Holds Cash.Proof.Kind.gt q220) => have q581 := (fun (q579 : Cash.Proof.Holds Cash.Proof.Kind.eq q324) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q579 q568 q366) :); have q582 := (Or.resolve_right
     (Or.imp q359 q364 (And.right q45)) q581 :); have q598 := (Cash.Proof.heqMul _ _ _ q582 (Cash.Proof.mulL _ _ _ _ _ _ q583 q592 q597) :); have q621 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q321 q334 q620)
     (Cash.Proof.heqMul _ _ _ q598 q612) (Cash.Proof.right1 _ _ _ _ _ q616 q617) :); have q628 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q290 q621 q627 :);
     have q640 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q628 q635 q639 :); have q645 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q226 q557 q578) q640 q644 :);
     (Cash.Proof.hfalse q645 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q366) q567 q646 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q42) q556 q648 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q40) q320 q650 :)
   have q654 := @Cash.Proof.cLeaf (Scale.R G) q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q656 := @Cash.Proof.cLeaf (Scale.R G) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   have q659 := Cash.Proof.right1 _ _ _ _ _ q27 (@Cash.Proof.azr (Scale.R G) q7 q29)
   have q660 := Cash.Proof.both _ _ _ _ _ _ _ q25 q659 (@Cash.Proof.azl (Scale.R G) q7 q29)
   have q665 := @Cash.Proof.cLeaf (Scale.R G) q7 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q666 := Cash.Proof.both _ _ _ _ _ _ _ q665 q48 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q668 := @Cash.Proof.cLeaf (Scale.R G) q7 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q669 := Cash.Proof.both _ _ _ _ _ _ _ q216 q668 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
   have q677 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q114 rfl
   have q678 := Cash.Proof.mulR _ _ _ _ _ _ q676 q677 (@Cash.Proof.aj (Scale.R G) q7 q153 q155)
   have q679 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q117) rfl
   have q680 := @Cash.Proof.mulL (Scale.R G) _ q29 q30 q51 q209 q176 q465 q679 q171 (@Cash.Proof.aj (Scale.R G) q7 q209 q176)
   have q681 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q122) rfl
   have q682 := @Cash.Proof.mulL (Scale.R G) _ q29 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q152 q153 q156 q681 q172 (@Cash.Proof.aj (Scale.R G) q7 q152 q153)
   have q683 := @Cash.Proof.mulR (Scale.R G) _ q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q32 q465 q156 (Cash.Proof.node q156 q465) q680 q682 (@Cash.Proof.ajs (Scale.R G) q7 q465 q156)
   have q684 := @Cash.Proof.right1 (Scale.R G) _ q152 q153 q153 q181 (Cash.Proof.node q152 q181) q180 (@Cash.Proof.aj (Scale.R G) q7 q152 q181)
   let q685 := Cash.Proof.node q209 q155
   have q686 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q155 q209) (@Cash.Proof.aj (Scale.R G) q7 q685 q176)
   have q687 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q152 q181) (Cash.Proof.node q685 q176)
   have q688 := Cash.Proof.mulL _ _ _ _ _ _ q678 q683 (Cash.Proof.both _ _ _ _ _ _ _ q684 q686 q687)
   have q689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   have q690 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q122) rfl
   have q691 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q124) rfl
   have q692 := @Cash.Proof.mulL (Scale.R G) _ q29 q30 q64 q132 q422 (Cash.Proof.node q132 q422) q690 q691 (@Cash.Proof.aj (Scale.R G) q7 q132 q422)
   have q693 := @Cash.Proof.ajs (Scale.R G) q7 q136 (Cash.Proof.node q132 q422)
   have q695 := Cash.Proof.heqMul _ _ _ q179 (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q153 q175 _ q422 q250 _ q496 q378 (@Cash.Proof.aj _ _ q422 q250)) (@Cash.Proof.mulL _ _ q104 q176 _ q109 q142 _ q107 q515
     (@Cash.Proof.aj _ _ q109 q142)) (@Cash.Proof.aj _ _ _ _))
   let q696 := Cash.Proof.node q133 q250
   have q697 := @Cash.Proof.right0 (Scale.R G) _ q422 q250 q422 q133 q696 q129 (@Cash.Proof.aj (Scale.R G) q7 q133 q250)
   have q698 := Cash.Proof.left1 _ _ _ _ _ q697 (@Cash.Proof.aj (Scale.R G) q7 q132 q696)
   let q699 := Cash.Proof.node q109 q136
   have q700 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q136 q109) (@Cash.Proof.aj (Scale.R G) q7 q699 q142)
   have q701 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q132 q696) (Cash.Proof.node q699 q142)
   have q703 := @Cash.Proof.cLeaf (Scale.R G) q7 q128 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q704 := @Cash.Proof.right0 (Scale.R G) _ q133 q250 q181 Cash.Proof.z q250 q703 (@Cash.Proof.azl (Scale.R G) q7 q250)
   have q705 := @Cash.Proof.both (Scale.R G) _ q152 q181 q132 q696 Cash.Proof.z q250 q250 q440 q704 (@Cash.Proof.azl (Scale.R G) q7 q250)
   let q706 := Cash.Proof.node q109 q209
   have q707 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q209 q109) q449 (@Cash.Proof.azr (Scale.R G) q7 q706)
   have q708 := Cash.Proof.both _ _ _ _ _ _ _ q707 q532 (@Cash.Proof.azr (Scale.R G) q7 q706)
   have q709 := Cash.Proof.both _ _ _ _ _ _ _ q705 q708 (@Cash.Proof.aj (Scale.R G) q7 q250 q706)
   have q711 := Cash.Proof.mulL _ _ _ _ _ _ q510 q379 (@Cash.Proof.aj (Scale.R G) q7 q139 q242)
   have q712 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q204 q212) q711
   have q714 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q227) rfl
   have q715 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q205 rfl
   have q716 := @Cash.Proof.mulR (Scale.R G) _ q221 q220 q304 q238 q139 (Cash.Proof.node q139 q238) q335 q715 (@Cash.Proof.ajs (Scale.R G) q7 q238 q139)
   have q717 := @Cash.Proof.aj (Scale.R G) q7 q252 (Cash.Proof.node q139 q238)
   have q719 := @Cash.Proof.right0 (Scale.R G) _ q209 q211 q139 Cash.Proof.z q211 q274 (@Cash.Proof.azl (Scale.R G) q7 q211)
   have q720 := @Cash.Proof.right0 (Scale.R G) _ q262 q110 q238 Cash.Proof.z q110 q551 (@Cash.Proof.azl (Scale.R G) q7 q110)
   have q721 := @Cash.Proof.both (Scale.R G) _ q139 q238 q269 q404 q211 q110 (Cash.Proof.node q211 q110) q719 q720 (@Cash.Proof.aj (Scale.R G) q7 q211 q110)
   have q723 := @Cash.Proof.left1 (Scale.R G) _ q139 q242 q211 Cash.Proof.z q139 q536 (@Cash.Proof.azr (Scale.R G) q7 q139)
   have q724 := @Cash.Proof.right0 (Scale.R G) _ q211 q110 q245 q139 (Cash.Proof.node q139 q110) q723 (@Cash.Proof.aj (Scale.R G) q7 q139 q110)
   have q725 := @Cash.Proof.aj (Scale.R G) q7 q175 (Cash.Proof.node q139 q110)
   have q727 := Cash.Proof.both _ _ _ _ _ _ _ q545 (@Cash.Proof.right0 _ _ q139 q110 q706 q109 _ (@Cash.Proof.left1 _ _ q109 q209 q139 _ q109 q259 (@Cash.Proof.azr _ _ q109)) (@Cash.Proof.aj (Scale.R G) q7 q109 q110))
     (@Cash.Proof.azl _ _ _)
   have q729 := Cash.Proof.both _ _ _ _ _ _ _ q394 q538 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q734 := Cash.Proof.hadd _ _ _ _ _ q162 (@Cash.Proof.heqMul _ _ _ _ _ q204 (@Cash.Proof.mulL _ _ q292 _ _ q304 _ _ q600 q163 (@Cash.Proof.aj _ _ q304 _))) (@Cash.Proof.left0 _ _ _ q39 _ q304 _ (@Cash.Proof.right1 _ _ q304 _ _ _ q304
     (@Cash.Proof.cLeaf _ _ q96 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q304)) (@Cash.Proof.aj _ _ q304 q39))
   have q735 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q736 := @Cash.Proof.left0 (Scale.R G) _ q304 q39 q37 q308 (Cash.Proof.node q308 q39) (@Cash.Proof.aj (Scale.R G) q7 q304 q37) (@Cash.Proof.aj (Scale.R G) q7 q308 q39)
   have q738 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   have q739 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q299 rfl
   have q740 := Cash.Proof.mulR _ _ _ _ _ _ q618 q739 (@Cash.Proof.aj (Scale.R G) q7 q589 q38)
   have q741 := @Cash.Proof.mulR (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.node q221 q220) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q292 q591 (Cash.Proof.node q292 q591) q738 q740 (@Cash.Proof.aj (Scale.R G) q7 q292 q591)
   have q742 := @Cash.Proof.right1 (Scale.R G) _ q589 q38 q29 Cash.Proof.z q589 q20 (@Cash.Proof.azr (Scale.R G) q7 q589)
   have q743 := @Cash.Proof.left0 (Scale.R G) _ q29 q30 q591 q589 (Cash.Proof.node q589 q30) q742 (@Cash.Proof.aj (Scale.R G) q7 q589 q30)
   have q744 := @Cash.Proof.aj (Scale.R G) q7 q293 (Cash.Proof.node q589 q30)
   have q745 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q31 q292) q743 q744
   have q748 := @Cash.Proof.cLeaf (Scale.R G) q7 q288 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q761 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q19) rfl
   have q762 := @Cash.Proof.right0 (Scale.R G) _ q29 q30 q38 Cash.Proof.z q30 q305 (@Cash.Proof.azl (Scale.R G) q7 q30)
   have q763 := @Cash.Proof.right1 (Scale.R G) _ q31 q32 q38 q30 (Cash.Proof.node q31 q30) q762 (@Cash.Proof.aj (Scale.R G) q7 q31 q30)
   have q768 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q342 rfl
   have q769 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
   have q770 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q346 rfl
   have q771 := @Cash.Proof.mulL (Scale.R G) _ q29 q30 q220 q505 q497 (Cash.Proof.node q505 q497) q769 q770 (@Cash.Proof.aj (Scale.R G) q7 q505 q497)
   have q772 := @Cash.Proof.ajs (Scale.R G) q7 q513 (Cash.Proof.node q505 q497)
   have q780 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q103) rfl
   have q781 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q338) rfl
   have q782 := Cash.Proof.mulL _ _ _ _ _ _ q780 q781 (@Cash.Proof.aj (Scale.R G) q7 q104 q339)
   have q783 := @Cash.Proof.aj (Scale.R G) q7 q410 (Cash.Proof.node q104 q339)
   have q784 := Cash.Proof.heqMul _ _ _ q389 (Cash.Proof.mulL _ _ _ _ _ _ q409 q782 q783)
   have q786 := @Cash.Proof.right0 (Scale.R G) _ q175 q257 q250 Cash.Proof.z q257 q545 (@Cash.Proof.azl (Scale.R G) q7 q257)
   have q787 := @Cash.Proof.both (Scale.R G) _ q422 q250 q422 q410 q133 q257 (Cash.Proof.node q133 q257) q129 q786 (@Cash.Proof.aj (Scale.R G) q7 q133 q257)
   have q788 := @Cash.Proof.aj (Scale.R G) q7 q132 (Cash.Proof.node q133 q257)
   have q789 := @Cash.Proof.right0 (Scale.R G) _ q104 q339 q109 Cash.Proof.z q339 q279 (@Cash.Proof.azl (Scale.R G) q7 q339)
   have q790 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.node q104 q339) q136 q109 q339 (Cash.Proof.node q339 q136) q789 (@Cash.Proof.aj (Scale.R G) q7 q339 q136)
   have q791 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q339 q136) q142
   have q792 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q787 q788) (Cash.Proof.left0 _ _ _ _ _ q790 q791) (@Cash.Proof.aj _ _ _ _)
   have q794 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q221 _ q31 q511 q155 _ (@Cash.Proof.mLeaf _ _ q24 q79 q415 _ _ _ (@Cash.Proof.preL _ _ t q8 q79 q414 1 q418) (@Eq.refl Bool true)) q677 (@Cash.Proof.aj _ _ q511 q155))
     (@Cash.Proof.mulL _ _ q29 q30 _ _ _ _ (@Cash.Proof.mulR _ _ q221 _ q29 q504 q152 _ (@Cash.Proof.mLeaf _ _ q19 q79 q425 _ _ _ (Cash.Proof.preL q3 _ _ _ 1 q297) (@Eq.refl Bool true)) q681 (@Cash.Proof.aj _ _ q504 q152))
     (@Cash.Proof.mulR _ _ q221 _ q30 q500 q153 _ (@Cash.Proof.mLeaf _ _ q26 q79 q420 _ _ _ (Cash.Proof.preL B _ _ _ 1 q418) (@Eq.refl Bool true)) q172 (@Cash.Proof.ajs _ _ q500 q153)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.ajs _ _ _ _)
   let q795 := Cash.Proof.node q500 q253
   have q796 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q253 q500) (@Cash.Proof.aj (Scale.R G) q7 q153 q795)
   let q797 := Cash.Proof.node q504 q152
   let q798 := Cash.Proof.node q153 q795
   have q799 := Cash.Proof.right1 _ _ _ _ _ q796 (@Cash.Proof.aj (Scale.R G) q7 q797 q798)
   let q800 := Cash.Proof.node q511 q245
   let q801 := Cash.Proof.node q244 q155
   have q802 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q245 q511) (@Cash.Proof.aj (Scale.R G) q7 q244 q155) (@Cash.Proof.aj (Scale.R G) q7 q800 q801)
   have q803 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q797 q798) (Cash.Proof.node q800 q801)
   have q805 := @Cash.Proof.right1 (Scale.R G) _ q504 q152 q132 Cash.Proof.z q504 q189 (@Cash.Proof.azr (Scale.R G) q7 q504)
   have q806 := @Cash.Proof.aLeaf (Scale.R G) q7 q128 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q807 := Cash.Proof.node q500 q250
   have q808 := @Cash.Proof.right1 (Scale.R G) _ q500 q253 q257 q250 q807 q258 (@Cash.Proof.aj (Scale.R G) q7 q500 q250)
   have q809 := Cash.Proof.both _ _ _ _ _ _ _ q806 q808 (@Cash.Proof.aj (Scale.R G) q7 q422 q807)
   have q810 := @Cash.Proof.aj (Scale.R G) q7 q504 (Cash.Proof.node q422 q807)
   have q811 := @Cash.Proof.right1 (Scale.R G) _ q244 q155 q136 Cash.Proof.z q244 q194 (@Cash.Proof.azr (Scale.R G) q7 q244)
   let q812 := Cash.Proof.node q242 q339
   have q813 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q339 q242) (@Cash.Proof.aj (Scale.R G) q7 q139 q812)
   let q814 := Cash.Proof.node q139 q812
   have q815 := Cash.Proof.right1 _ _ _ _ _ q813 (@Cash.Proof.aj (Scale.R G) q7 q511 q814)
   let q816 := Cash.Proof.node q511 q814
   have q817 := Cash.Proof.both _ _ _ _ _ _ _ q815 q811 (@Cash.Proof.aj (Scale.R G) q7 q816 q244)
   have q818 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q816 q244) q142
   have q819 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q805 q809 q810) (Cash.Proof.left0 _ _ _ _ _ q817 q818) (@Cash.Proof.aj _ _ _ _)
   have q821 := @Cash.Proof.cLeaf (Scale.R G) q7 q425 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q822 := @Cash.Proof.right0 (Scale.R G) _ q426 q349 q504 Cash.Proof.z q349 q821 (@Cash.Proof.azl (Scale.R G) q7 q349)
   have q823 := @Cash.Proof.cLeaf (Scale.R G) q7 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q824 := @Cash.Proof.right1 (Scale.R G) _ q351 q153 q422 Cash.Proof.z q351 q823 (@Cash.Proof.azr (Scale.R G) q7 q351)
   have q825 := @Cash.Proof.cLeaf (Scale.R G) q7 q420 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q826 := @Cash.Proof.left0 (Scale.R G) _ q500 q250 q421 Cash.Proof.z q250 q825 (@Cash.Proof.azl (Scale.R G) q7 q250)
   have q827 := @Cash.Proof.both (Scale.R G) _ q422 q807 q484 q421 q351 q250 (Cash.Proof.node q351 q250) q824 q826 (@Cash.Proof.aj (Scale.R G) q7 q351 q250)
   have q828 := @Cash.Proof.aj (Scale.R G) q7 q349 (Cash.Proof.node q351 q250)
   have q829 := @Cash.Proof.cLeaf (Scale.R G) q7 q415 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q830 := @Cash.Proof.left0 (Scale.R G) _ q139 q812 q209 Cash.Proof.z q812 q274 (@Cash.Proof.azl (Scale.R G) q7 q812)
   have q831 := @Cash.Proof.both (Scale.R G) _ q511 q814 q416 q209 Cash.Proof.z q812 q812 q829 q830 (@Cash.Proof.azl (Scale.R G) q7 q812)
   have q832 := @Cash.Proof.aj (Scale.R G) q7 q812 (Cash.Proof.node q244 q354)
   have q833 := Cash.Proof.both _ _ _ _ _ _ _ q831 (@Cash.Proof.aj (Scale.R G) q7 q244 q354) q832
   have q834 := Cash.Proof.both _ _ _ _ _ _ _ q833 q193 (@Cash.Proof.azr _ _ _)
   have q835 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q822 q827 q828) q834 (@Cash.Proof.aj _ _ _ _)
   have q837 := Cash.Proof.right0 _ _ _ _ _ q267 (@Cash.Proof.azl (Scale.R G) q7 q339)
   have q838 := @Cash.Proof.right1 (Scale.R G) _ q238 q102 q110 Cash.Proof.z q238 q280 (@Cash.Proof.azr (Scale.R G) q7 q238)
   have q839 := @Cash.Proof.cLeaf (Scale.R G) q7 q353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q840 := @Cash.Proof.both (Scale.R G) _ q110 q513 q244 q354 q238 Cash.Proof.z q238 q838 q839 (@Cash.Proof.azr (Scale.R G) q7 q238)
   have q841 := @Cash.Proof.both (Scale.R G) _ q211 (Cash.Proof.node q110 q513) q812 (Cash.Proof.node q244 q354) q339 q238 (Cash.Proof.node q339 q238) q837 q840 (@Cash.Proof.aj (Scale.R G) q7 q339 q238)
   have q842 := @Cash.Proof.cLeaf (Scale.R G) q7 q348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q843 := @Cash.Proof.cLeaf (Scale.R G) q7 q350 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q844 := @Cash.Proof.both (Scale.R G) _ q497 q175 q351 q250 Cash.Proof.z Cash.Proof.z Cash.Proof.z q843 q273 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q845 := @Cash.Proof.both (Scale.R G) _ q505 (Cash.Proof.node q497 q175) q349 (Cash.Proof.node q351 q250) Cash.Proof.z Cash.Proof.z Cash.Proof.z q842 q844 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q846 := @Cash.Proof.azl (Scale.R G) q7 (Cash.Proof.node q339 q238)
   have q848 := @Cash.Proof.cLeaf (Scale.R G) q7 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q849 := Cash.Proof.both _ _ _ _ _ _ _ q848 q261 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q859 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl (Scale.R G) q7 q30)
   have q861 := Cash.Proof.left1 _ _ _ _ _ q27 (@Cash.Proof.azr (Scale.R G) q7 q304)
   have q866 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q867 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q468 rfl
   have q868 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q571 rfl
   have q869 := @Cash.Proof.mulL (Scale.R G) _ q221 q220 q44 q602 q605 q625 q867 q868 (@Cash.Proof.aj (Scale.R G) q7 q602 q605)
   have q870 := @Cash.Proof.mulL (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.node q221 q220) q44 q39 q625 (Cash.Proof.node q625 q39) q866 q869 (@Cash.Proof.ajs (Scale.R G) q7 q39 q625)
   have q876 := @Cash.Proof.both (Scale.R G) _ q301 (Cash.Proof.leaf ⟨0, 1, 0⟩ q130) q589 q38 Cash.Proof.z q631 q631 q748 q630 (@Cash.Proof.azl (Scale.R G) q7 q631)
   have q877 := Cash.Proof.right0 _ _ _ _ _ q876 (@Cash.Proof.aj (Scale.R G) q7 q631 q30)
   have q878 := @Cash.Proof.aj (Scale.R G) q7 q595 (Cash.Proof.node q631 q30)
   have q879 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   have q880 := Cash.Proof.mulR _ _ _ _ _ _ q298 q879 (@Cash.Proof.aj _ _ q301 _)
   have q882 := Cash.Proof.right0 _ _ _ _ _ q565 (@Cash.Proof.azl (Scale.R G) q7 q573)
   have q883 := Cash.Proof.right0 _ _ _ _ _ q882 (@Cash.Proof.aj (Scale.R G) q7 q573 q575)
   have q884 := @Cash.Proof.right1 (Scale.R G) _ q631 q30 q39 Cash.Proof.z q631 q27 (@Cash.Proof.azr (Scale.R G) q7 q631)
   have q885 := @Cash.Proof.both (Scale.R G) _ q304 q39 q595 (Cash.Proof.node q631 q30) q577 q631 (Cash.Proof.node q577 q631) q883 q884 (@Cash.Proof.aj (Scale.R G) q7 q577 q631)
   have q887 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
   have q888 := @Cash.Proof.right0 (Scale.R G) _ q29 q30 q613 q614 (Cash.Proof.node q614 q30) (@Cash.Proof.aj (Scale.R G) q7 q613 q29) (@Cash.Proof.aj (Scale.R G) q7 q614 q30)
   have q889 := @Cash.Proof.aj (Scale.R G) q7 q31 (Cash.Proof.node q614 q30)
   have q892 := @Cash.Proof.cLeaf (Scale.R G) q7 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q893 := Cash.Proof.both _ _ _ _ _ _ _ q892 q305 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q894 := Cash.Proof.right0 _ _ _ _ _ q893 (@Cash.Proof.azl (Scale.R G) q7 q30)
   have q895 := @Cash.Proof.left1 (Scale.R G) _ q577 q631 (Cash.Proof.node q614 q30) q30 (Cash.Proof.node q577 q30) q894 (@Cash.Proof.aj (Scale.R G) q7 q577 q30)
   have q897 := @Cash.Proof.cLeaf (Scale.R G) q7 q414 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q898 := @Cash.Proof.cLeaf (Scale.R G) q7 q574 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q899 := Cash.Proof.both _ _ _ _ _ _ _ q897 q898 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q900 := Cash.Proof.both _ _ _ _ _ _ _ q899 q27 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q908 := fun (q653 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q31 q32)) => have q694 := (Cash.Proof.hmul _ _ _ _ _ q653 q148 (Cash.Proof.mulL _ _ _ _ _ _ q689 q692 q693) :);
     have q702 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q694 q695 (Cash.Proof.both _ _ _ _ _ _ _ q698 q700 q701) :); have q756 := (fun (q655 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => have q663 := (fun
     (q657 : Cash.Proof.Holds Cash.Proof.Kind.ge q62) => have q661 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hmul _ _ _ _ q77 q62 _ q54 q657 q13) q653 q660 :); have q662 := (@Cash.Proof.hadd
     (Scale.R G) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q38 q29 Cash.Proof.z (Cash.Proof.hmul _ _ _ _ _ q46 q655 q658) q661 q305 :); (Cash.Proof.hfalse q662 :) :); have q671 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q46 q655 q658) q653 (@Cash.Proof.right1 _ _ q31 q32 q38 q30 _ (@Cash.Proof.right0 _ _ q29 q30 q38 _ q30 q305 (@Cash.Proof.azl _ _ q30)) (@Cash.Proof.aj (Scale.R G) q7 q31 q30)) :); have q673 := (fun
     (q667 : Cash.Proof.Holds Cash.Proof.Kind.ge q65) => have q670 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q54 q667 q669) q13 :); have q672 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q670 q671 q28 :);
     (Cash.Proof.hfalse q672 :) :); have q713 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q148 q54 q213) q655 q331 :); have q718 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q713 q226
     (Cash.Proof.mulR _ _ _ _ _ _ q714 q716 q717) :); have q722 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q718 q412 (Cash.Proof.both _ _ _ _ _ _ _ q444 q721 q376) :); have q726 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q712 q722
     (Cash.Proof.right1 _ _ _ _ _ q724 q725) :); have q746 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q653 (Cash.Proof.hmul _ _ _ _ _ q655 q226 q741) q745 :); have q754 := (fun (q664 : Cash.Proof.Holds Cash.Proof.Kind.gt q44) =>
     have q737 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q734 (Cash.Proof.hmul _ _ _ _ _ q148 q664 q735) q736 :); have q747 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q737 q746
     (@Cash.Proof.both _ _ q308 q39 q293 _ _ q589 q589 (@Cash.Proof.both _ _ q304 q37 q292 q31 _ _ _ q565 q25 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)) (@Cash.Proof.right1 _ _ q589 q30 q39 _ q589 q27 (@Cash.Proof.azr
     (Scale.R G) q7 q589)) (@Cash.Proof.azl _ _ q589)) :); have q750 := (fun (q732 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) => have q733 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q732 q93) q286 :);
     have q749 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q733 q747 q748 :); (Cash.Proof.hfalse q749 :) :); have q752 := (fun (q674 : Cash.Proof.Holds Cash.Proof.Kind.gt q77) =>
     have q710 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q653 q674 q688) q702 q709 :); have q728 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q710 q726 q727 :);
     have q731 := (fun (q675 : Cash.Proof.Holds Cash.Proof.Kind.eq q92) => have q730 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ q92 _ _ q675 q95) q105) q728 q729 :);
     (Cash.Proof.hfalse q730 :) :); (Or.elim (Or.imp q85 q89 (And.right q90)) q731 q750 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q666) q673 q752 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q656) q663 q754 :) :);
     have q785 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q694 q784 (@Cash.Proof.both _ _ _ q136 q410 _ _ _ _ (@Cash.Proof.left1 _ _ q132 q422 q410 _ _ (@Cash.Proof.aj _ _ q422 q410) (@Cash.Proof.aj _ _ q132 _))
     (@Cash.Proof.ajs _ _ q136 _) (@Cash.Proof.aj _ _ _ _)) :); have q793 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q695 q785 q792 :); have q804 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q255
     (Cash.Proof.hmul _ _ _ _ _ q653 q334 q794) (Cash.Proof.both _ _ _ _ _ _ _ q799 q802 q803) :); have q820 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q793 q804 q819 :); have q906 := (fun
     (q757 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) => have q851 := (fun (q767 : Cash.Proof.Holds Cash.Proof.Kind.gt q220) => have q773 := (Cash.Proof.hmul _ _ _ _ _ q653 q767
     (Cash.Proof.mulL _ _ _ _ _ _ q768 q771 q772) :); have q776 := (fun (q774 : Cash.Proof.Holds Cash.Proof.Kind.eq q324) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q774 q767 q366) :); have q777 := (Or.resolve_right (Or.imp q359 q364
     (And.right q45)) q776 :); have q778 := (Cash.Proof.heqMul _ _ _ q777 (Cash.Proof.mulL _ _ _ _ _ _ q371 q375 q376) :); have q779 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q773 q778 (@Cash.Proof.both _ _ _ q513 q175 _ _ _ _
     (@Cash.Proof.left1 _ _ q505 q497 q175 _ _ (@Cash.Proof.aj (Scale.R G) q7 q497 q175) q526) (@Cash.Proof.right1 _ _ q211 q110 q513 _ _ (@Cash.Proof.ajs _ _ q513 q110) (@Cash.Proof.aj _ _ q211 _)) (@Cash.Proof.aj _ _ _ _)) :);
     have q836 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q820 (@Cash.Proof.heqMul _ _ _ _ _ q777 q493) q835 :); have q847 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q779 q836
     (Cash.Proof.both _ _ _ _ _ _ _ q845 q841 q846) :); have q850 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hmul _ _ _ _ q292 _ _ (@Cash.Proof.hmul _ _ _ _ q51 _ q292
     (Cash.Proof.hadd _ _ _ _ _ q148 q54 q213) q757 q201) q334 (@Cash.Proof.mulR _ _ q221 _ q292 q262 q387 _ q230 q384 (@Cash.Proof.ajs _ _ q262 q387))) q847 q849 :); (Cash.Proof.hfalse q850 :) :); have q853 := (fun
     (q758 : Cash.Proof.Holds Cash.Proof.Kind.ge q62) => have q766 := (fun (q759 : Cash.Proof.Holds Cash.Proof.Kind.ge q324) => have q760 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q46 q759 q325) q17 :);
     have q764 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q760 q761) q653 q763 :); have q765 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hmul _ _ _ _ q77 q62 _ q54 q758 q13) q764 q28 :);
     (Cash.Proof.hfalse q765 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q366) q766 q851 :) :); have q856 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q148 q54 q213) q757 q201 :);
     have q890 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q757 q148 q887) q653 (Cash.Proof.right1 _ _ _ _ _ q888 q889) :); have q904 := (fun (q854 : Cash.Proof.Holds Cash.Proof.Kind.gt q44) =>
     have q864 := (fun (q855 : Cash.Proof.Holds Cash.Proof.Kind.ge q324) => have q857 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q46 q855 q325) q17 :); have q858 := (Cash.Proof.hadd _ _ _ _ _
     (Cash.Proof.heqMul _ _ _ q857 q761) q653 q763 :); have q860 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q858 (Cash.Proof.hmul _ _ _ _ _ q148 q854 q735) q859 :);
     have q862 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q734 q860 q861 :); have q863 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q856 q862 q623 :); (Cash.Proof.hfalse q863 :) :);
     have q891 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q890 (Cash.Proof.hmul _ _ _ _ _ q148 q854 q735) (@Cash.Proof.left0 _ _ q31 _ q37 _ _ q71 (@Cash.Proof.azl _ _ _)) :); have q902 := (fun
     (q865 : Cash.Proof.Holds Cash.Proof.Kind.gt q220) => have q873 := (fun (q871 : Cash.Proof.Holds Cash.Proof.Kind.eq q324) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q871 q865 q366) :); have q874 := (Or.resolve_right
     (Or.imp q359 q364 (And.right q45)) q873 :); have q875 := (Cash.Proof.heqMul _ _ _ q874 (Cash.Proof.mulL _ _ _ _ _ _ q583 q592 q597) :); have q881 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q757 q334 q880) q875 (Cash.Proof.right1 _ _ _ _ _ q877 q878) :); have q886 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q734 q881 q885 :);
     have q896 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q886 q891 q895 :); have q901 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q226 q854 q870) q896 q900 :);
     (Cash.Proof.hfalse q901 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q366) q864 q902 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q656) q853 q904 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q654) q756 q906 :)
   have q910 := fun (q1 : ¬q4 = (B - t) * k) => Or.elim (Or.imp q22 q35 (Cash.Proof.neCases _ _ _ q1)) q652 q908
   exact Classical.byContradiction q910)

theorem Free.div (u : U.Free B m) : U.Free B (U.dim/B) :=
  u.mass_eq (by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := B * (Sub.dim U / B)
                 have q4 := @Scale.instIsStrictOrderedRingR G
                 let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                 have q6 := @Cash.Rules.div_rule (Scale.R G) q5 (Sub.dim U) B
                 let q7 := Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps
                 have q8 := Cash.Proof.preL (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q5 q7)
                 have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                 have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q5 (B⁻¹)) q9
                 have q11 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q5 q7)
                 have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Sub.dim U) _ _ _ 1 q11) rfl
                 have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) (Eq.trans q6 q10) q12
                 let q14 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
                 have q15 := @Cash.Proof.cLeaf (Scale.R G) q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim U)) q15
                 have q17 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.aj _ _ _ _)
                 have q18 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (Sub.dim U) q2) => Cash.Proof.certify _ _ _ _ q17 q3
                 let q20 := Cash.Proof.pre B 1 q7
                 let q21 := Cash.Proof.pre (Sub.dim U) 1 q20
                 have q22 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                 have q24 := @Cash.Proof.ajs (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q23
                 have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim U)) (Cash.Proof.normNeg _ _ _ q13 q22) q24
                 have q26 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Sub.dim U)) => Cash.Proof.certify _ _ _ _ q25 q19
                 let q28 := Cash.Proof.pre B 1 Cash.Proof.eps
                 have q29 := @Cash.Proof.cLeaf (Scale.R G) q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                 let q33 := Cash.Proof.pre (Sub.dim U) 1 q7
                 let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                 have q35 := @Cash.Proof.cLeaf (Scale.R G) q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                 have q38 := @Cash.Proof.epsL (Scale.R G) q5 (Cash.Proof.pre m 1 Cash.Proof.eps)
                 have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q38) rfl
                 have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Sub.dim U) _ _ _ 1 q11) rfl
                 have q42 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normMul _ _ B m q31 _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) (@Cash.Proof.normAtom _ _ m) q39) q16
                   (@Cash.Proof.aj _ _ _ _)) (dim u)
                 let q43 := Cash.Proof.pre B 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
                 have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q43) rfl
                 have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q14) rfl
                 have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj _ _ _ _)
                 have q48 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q49 := @Cash.Proof.azl (Scale.R G) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                 have q51 := @Cash.Proof.cLeaf (Scale.R G) q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) q29
                 have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) q56 (@Cash.Proof.azl (Scale.R G) q5 q37)
                 have q59 := fun (q55 : B = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q55
                 have q61 := @Cash.Proof.cLeaf (Scale.R G) q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ B _ q31 _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) (@Cash.Proof.normAtom (Scale.R G) q5 (B⁻¹)) (@Cash.Proof.mLeaf _ _ q28 q7 q20 _ _ _ q11 rfl)) q61
                 have q63 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                 have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R G) q5) q62 q63
                 have q66 := fun (q60 : B * B⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q64 q60
                 have q67 := And.right (@Cash.Rules.inv_rule (Scale.R G) q5 B)
                 have q68 := Or.imp q59 q66 (And.right (And.right (And.right q67)))
                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q5 q14) rfl
                 have q73 := Cash.Proof.preR (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q5 q20)
                 have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                 let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                 have q81 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                 have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
                 let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                 have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (B⁻¹)) q85 (@Cash.Proof.azr (Scale.R G) q5 q86)
                 have q89 := fun (q84 : 0 ≤ B⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 q84
                 have q92 := fun (q90 : B < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 q90
                 have q93 := Or.imp q89 q92 (And.left (@Cash.Rules.inv_rule (Scale.R G) q5 B))
                 have q97 := @Cash.Proof.cLeaf (Scale.R G) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q99 := Cash.Proof.preR (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q5 q7)
                 have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                 have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q33) rfl
                 have q103 := @Cash.Proof.cLeaf (Scale.R G) q5 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (B⁻¹)) q97
                 have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) q109 (@Cash.Proof.azl (Scale.R G) q5 q83)
                 have q112 := fun (q108 : B⁻¹ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 q108
                 have q114 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) q85 (@Cash.Proof.azr (Scale.R G) q5 q31)
                 have q116 := fun (q113 : 0 < B) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q114 q113
                 have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q28) rfl
                 have q139 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14))) => have q47 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q42 q46) q27
                   (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) q15 (@Cash.Proof.azr _ _ _)) :); have q77 := (fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.gt q31) => have q71 := (fun
                   (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q69 q54 q35) :); have q75 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left q68 q71) (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :);
                   have q76 := (Cash.Proof.hadd _ _ _ _ _ q75 q27 (@Cash.Proof.both _ _ q23 _ _ _ _ _ _ q48 q15 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q76 :) :); have q125 := (fun (q106 : Cash.Proof.Holds Cash.Proof.Kind.gt q86) =>
                   have q119 := (fun (q117 : Cash.Proof.Holds Cash.Proof.Kind.ge q83) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q117 q106 q81) :); have q120 := (Or.resolve_left (Or.imp q112 q116 (And.left q67)) q119 :);
                   have q122 := (fun (q107 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q107 q120 q35) :); have q123 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left q68 q122)
                   (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :); have q124 := (Cash.Proof.hadd _ _ _ _ _ q123 q27 (@Cash.Proof.both _ _ q23 _ _ _ _ _ _ q48 q15 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :);
                   (Cash.Proof.hfalse q124 :) :); have q129 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.ge q31) => have q78 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.ge q34) =>
                   have q50 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q32 q41) q47 (Cash.Proof.right0 _ _ _ _ _ q48 q49) :); have q53 := (fun
                   (q36 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => have q40 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q30 q36 q29) q39 :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q50 q51 :);
                   (Cash.Proof.hfalse q52 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q35) q53 q77 :) :); have q96 := (fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.gt q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q94 q30 q35) :);
                   have q127 := (fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.gt q80) => have q105 := (fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.ge q83) => have q98 := (Cash.Proof.heq _ _ (Or.resolve_right q93 q96) q82 q97 :);
                   have q102 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q98 q100) q101 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q102 q79 q103) :) :); (Or.elim (Cash.Proof.branchWeak _ _ q81) q105 q125 :) :); (Or.elim
                   (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q78 q127 :) :); have q137 := (fun (q130 : Cash.Proof.Holds Cash.Proof.Kind.gt q37) => have q134 := (fun
                   (q131 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => have q133 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q131 q132) q130 q29 :); (Cash.Proof.hfalse q133 :) :); have q135 := (Cash.Proof.heqMul _ _ _
                   (Or.resolve_left q68 q134) (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :); have q136 := (Cash.Proof.hadd _ _ _ _ _ q135 q27 (@Cash.Proof.both _ _ q23 _ _ _ _ _ _ q48 q15 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :);
                   (Cash.Proof.hfalse q136 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q29) q129 q137 :)
                 have q142 := @Cash.Proof.cLeaf (Scale.R G) q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q146 := @Cash.Proof.cLeaf (Scale.R G) q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q21) rfl
                 have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q14) rfl
                 have q156 := Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@Cash.Proof.aj _ _ _ _)
                 have q192 := fun (q140 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14))) => have q158 := (fun (q149 : Cash.Proof.Holds Cash.Proof.Kind.gt q31) => have q152 := (fun
                   (q150 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q150 q149 q35) :); have q153 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left q68 q152)
                   (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :); have q157 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q153 q156) q140 (@Cash.Proof.both _ _ _ _ q23 _ _ _ _ q22 (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azl
                   (Scale.R G) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q157 :) :); have q179 := (fun (q169 : Cash.Proof.Holds Cash.Proof.Kind.gt q86) => have q173 := (fun (q171 : Cash.Proof.Holds Cash.Proof.Kind.ge q83) =>
                   Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q171 q169 q81) :); have q174 := (Or.resolve_left (Or.imp q112 q116 (And.left q67)) q173 :); have q176 := (fun (q170 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) =>
                   Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q170 q174 q35) :); have q177 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left q68 q176) (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :); have q178 := (Cash.Proof.hadd _ _ _ _ _
                   (Cash.Proof.heqMul _ _ _ q177 q156) q140 (@Cash.Proof.both _ _ _ _ q23 _ _ _ _ q22 (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q178 :) :); have q183 := (fun
                   (q141 : Cash.Proof.Holds Cash.Proof.Kind.ge q31) => have q160 := (fun (q143 : Cash.Proof.Holds Cash.Proof.Kind.ge q80) => have q145 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                   (@Cash.Proof.hmul _ _ _ _ q31 q80 _ q141 q143 q12) (@Cash.Proof.hadd _ _ _ _ _ _ _ q42 q140 (@Cash.Proof.both _ _ _ _ q23 _ _ _ _ (@Cash.Proof.ajs _ _ _ q23) (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azr _ _ _)))
                   (@Cash.Proof.right0 _ _ q23 _ _ _ _ q22 (@Cash.Proof.azl _ _ _)) :); have q148 := (fun (q144 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                   (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heqMul _ _ q31 _ _ (@Cash.Proof.heq _ _ q31 q37 q141 q144 q29) q39) q44) q145 q146 :); (Cash.Proof.hfalse q147 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q35) q148 q158 :) :);
                   have q165 := (fun (q163 : Cash.Proof.Holds Cash.Proof.Kind.gt q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q163 q141 q35) :); have q181 := (fun (q161 : Cash.Proof.Holds Cash.Proof.Kind.gt q34) => have q168 := (fun
                   (q162 : Cash.Proof.Holds Cash.Proof.Kind.ge q83) => have q166 := (Cash.Proof.heq _ _ (Or.resolve_right q93 q165) q162 q97 :); have q167 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q166 q100) q161 q142 :);
                   (Cash.Proof.hfalse q167 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q81) q168 q179 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q142) q160 q181 :) :); have q190 := (fun (q184 : Cash.Proof.Holds Cash.Proof.Kind.gt q37) =>
                   have q187 := (fun (q185 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => have q186 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q185 q132) q184 q29 :); (Cash.Proof.hfalse q186 :) :);
                   have q188 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left q68 q187) (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q24) :); have q189 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q188 q156) q140
                   (@Cash.Proof.both _ _ _ _ q23 _ _ _ _ q22 (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q189 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q29) q183 q190 :)
                 have q194 := fun (q1 : ¬Sub.dim U = q2) => Or.elim (Or.imp q18 q26 (Cash.Proof.neCases _ _ _ q1)) q139 q192
                 exact Classical.byContradiction q194))

set_option maxHeartbeats 4000000 in
/-- Direct summands of a free bar. -/
theorem free_of_summand (w : (U ⊔ V).Free B k) (disj : U ⊓ V = ⊥) (dim : U.dim = B*m) :
    U.Free B m := by
  have z : ((U ⊔ V).roll B) = ⊥ := w.kill
  rw [roll_sup,sup_eq_bot_iff] at z
  apply free_of_lower w.nonneg dim z.1
  intro t t0 tb
  have d : V.dim = B*(k-m) := by
    have := dim_inf_add_sup U V
    rw [disj, dim_bot, w.dim] at this
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
     have q5 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre k 1 Cash.Proof.eps)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q5) rfl
     have q7 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q7) rfl
     have q9 := Cash.Proof.mulR _ _ _ _ _ _ q6 q8 (@Cash.Proof.aj _ _ _ _)
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normSub _ _ k m _ _ _ (@Cash.Proof.normAtom _ _ k) (@Cash.Proof.normNeg _ _ m _ _ (@Cash.Proof.normAtom _ _ m)
       (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q9
     let q11 := Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf (Scale.R G) q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) q12
     have q14 := Cash.Proof.normSub _ _ _ _ _ q10 q13 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q15 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (Sub.dim V) (B * (k - m))) => Cash.Proof.certify _ _ _ _ q14 q2
     let q17 := Cash.Proof.pre B 1 (Cash.Proof.pre k 1 Cash.Proof.eps)
     have q18 := @Cash.Proof.cLeaf (Scale.R G) q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q19 := Cash.Proof.pre B 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q20 := @Cash.Proof.cLeaf (Scale.R G) q4 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q21 := Cash.Proof.both _ _ _ _ _ _ _ q18 q20 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     have q23 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q22
     let q24 := Cash.Proof.node q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
     have q25 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q24
     have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) (Cash.Proof.normNeg _ _ _ q10 q21) (Cash.Proof.right1 _ _ _ _ _ q23 q25)
     have q27 := fun (q16 : Cash.Proof.cmp Cash.Proof.Kind.gt (B * (k - m)) (Sub.dim V)) => Cash.Proof.certify _ _ _ _ q26 q16
     let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q7) rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normAtom (Scale.R G) q4 m) q31
     let q33 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
     have q34 := @Cash.Proof.cLeaf (Scale.R G) q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) q34
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     have q37 := @Cash.Proof.normSub (Scale.R G) _ (B * m) (Sub.dim U) q22 q36 (Cash.Proof.node q22 q36) q32 q35 (@Cash.Proof.aj (Scale.R G) q4 q22 q36)
     have q38 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 dim
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.normMul _ _ B k _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normAtom _ _ k) q6) (@Cash.Proof.azl _ _ _)) q18
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim V)) (@Cash.Proof.ajs _ _ _ _)) q39 (@Cash.Proof.ajs _ _ _ _)
     have q41 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 this
     have q42 := @Cash.Proof.cLeaf (Scale.R G) q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     have q44 := Cash.Proof.right0 _ _ _ _ _ q42 (@Cash.Proof.azl (Scale.R G) q4 q43)
     have q45 := @Cash.Proof.left1 (Scale.R G) _ q29 q30 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q43) q43 (Cash.Proof.node q29 q43) q44 (@Cash.Proof.aj (Scale.R G) q4 q29 q43)
     have q46 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.node q29 q43)
     have q48 := @Cash.Proof.cLeaf (Scale.R G) q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := @Cash.Proof.cLeaf (Scale.R G) q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q52 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.node q29 q30))) => have q47 := (Cash.Proof.hadd _ _ _ _ _ q28 q41 (Cash.Proof.both _ _ _ _ _ _ _ q18 q45 q46) :);
       have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q47 q50 :); (Cash.Proof.hfalse q51 :)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q19) rfl
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q33) rfl
     have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj (Scale.R G) q4 q29 q43)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q17) rfl
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q11) rfl
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q33) rfl
     have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj (Scale.R G) q4 q30 q36)
     have q61 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.node q30 q36)
     have q62 := Cash.Proof.heqMul _ _ _ q41 (Cash.Proof.mulL _ _ _ _ _ _ q57 q60 q61)
     have q63 := @Cash.Proof.cLeaf (Scale.R G) q4 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 (@Cash.Proof.left1 _ _ q22 _ _ q36 _ (@Cash.Proof.right0 _ _ q30 q36 _ _ q36 q12 (@Cash.Proof.azl _ _ q36)) (@Cash.Proof.aj (Scale.R G) q4 q22 q36)) (@Cash.Proof.azl _ _ _)
     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q20 q34 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q67 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q24)) => have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q38 q56)
       (Cash.Proof.hadd _ _ _ _ _ q53 q62 q64) q65 :); (Cash.Proof.hfalse q66 :)
     have q69 := fun (q1 : ¬Sub.dim V = B * (k - m)) => Or.elim (Or.imp q15 q27 (Cash.Proof.neCases _ _ _ q1)) q52 q67
     exact Classical.byContradiction q69)
  have h := w.dim_roll t
  rw [roll_sup] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := roll U t
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   let q5 := Cash.Proof.pre k 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R G) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q10 := Cash.Proof.pre t 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.pre (max t 0) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   let q14 := Cash.Proof.node q11 q13
   have q15 := And.left (@Cash.Rules.max_rule (Scale.R G) q4 t 0)
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q16
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max t 0)) q17 (@Cash.Proof.ajs _ _ _ _)
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 q15
   have q21 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q5)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.preR k _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q12)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
   let q25 := Cash.Proof.pre t 1 q5
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q27 := Cash.Proof.pre k 1 q12
   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs (Scale.R G) q4 q26 q28)
   have q30 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre m 1 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q30) rfl
   have q32 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q12)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q34 := Cash.Proof.pre t 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   let q36 := Cash.Proof.pre m 1 q12
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs (Scale.R G) q4 q35 q37)
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q29 q38 (@Cash.Proof.aj _ _ _ _)
   have q40 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q13
   have q41 := @Cash.Proof.cLeaf (Scale.R G) q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (max t 0)) q41
   have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q42 q40
   have q44 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @Cash.Proof.cLeaf (Scale.R G) q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q44 q45 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   let q47 := B - max t 0
   let q48 := max q47 0
   let q49 := Cash.Proof.pre q48 1 Cash.Proof.eps
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q52 := @Cash.Proof.ajs (Scale.R G) q4 q50 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q51)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q48) (Cash.Proof.normNeg _ _ _ q43 q46) q52
   have q54 := And.left (@Cash.Rules.max_rule (Scale.R G) q4 q47 0)
   have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 q54
   have q56 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q5)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   have q58 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q12)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   let q60 := Cash.Proof.pre B 1 q5
   let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q63 := Cash.Proof.mulR _ _ _ _ _ _ q57 q59 (@Cash.Proof.ajs (Scale.R G) q4 q61 q62)
   have q64 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q49)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   let q66 := Cash.Proof.node q62 q61
   let q67 := Cash.Proof.pre k 1 q49
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ q63 q65 (@Cash.Proof.aj (Scale.R G) q4 q66 q68)
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q71 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q70
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q17 q71
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q30) rfl
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q30) rfl
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.ajs _ _ q35 _)
   have q76 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAtom (Scale.R G) q4 m) q75
   let q77 := Cash.Proof.pre (Sub.dim q2) 1 Cash.Proof.eps
   have q78 := @Cash.Proof.cLeaf (Scale.R G) q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim q2)) q78
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
   let q81 := Cash.Proof.pre B 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   have q83 := @Cash.Proof.aj (Scale.R G) q4 q82 (Cash.Proof.node q35 q80)
   have q84 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q35 q80) q83
   let q86 := Cash.Proof.node q80 q68
   have q87 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q68 q80) (@Cash.Proof.aj (Scale.R G) q4 q35 q86)
   let q88 := Cash.Proof.node q35 q86
   have q89 := Cash.Proof.right1 _ _ _ _ _ q87 (@Cash.Proof.aj (Scale.R G) q4 q82 q88)
   have q90 := @Cash.Proof.aj (Scale.R G) q4 q66 (Cash.Proof.node q82 q88)
   have q92 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (roll V t))
   have q93 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim q2)) q92 (@Cash.Proof.aj _ _ _ _)
   let q94 := q2 ⊓ roll V t
   have q95 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim q94)
   have q96 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (q2 ⊔ roll V t))
   have q97 := Cash.Proof.normAdd _ _ _ _ _ q95 q96 (@Cash.Proof.ajs _ _ _ _)
   let q98 := Cash.Proof.pre (Sub.dim (q2 ⊔ roll V t)) 1 Cash.Proof.eps
   have q99 := @Cash.Proof.cLeaf (Scale.R G) q4 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q100 := Cash.Proof.pre (Sub.dim q94) 1 Cash.Proof.eps
   have q101 := @Cash.Proof.cLeaf (Scale.R G) q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q99 q101 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   let q104 := Cash.Proof.pre (Sub.dim (roll V t)) 1 Cash.Proof.eps
   let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
   let q106 := Cash.Proof.node q103 q105
   let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q100
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
   let q109 := Cash.Proof.node q107 q106
   have q110 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q106 q107) (@Cash.Proof.aj (Scale.R G) q4 q108 q109)
   have q111 := Cash.Proof.normSub _ _ _ _ _ q93 (Cash.Proof.normNeg _ _ _ q97 q102) q110
   have q112 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q111 (@dim_inf_add_sup G kx C X q2 (roll V t))
   have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q95 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _))
     (@dim_nonneg G kx C X q94)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q30) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@Cash.Proof.ajs (Scale.R G) q4 q116 q117)
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   have q120 := @Cash.Proof.aj (Scale.R G) q4 q117 (Cash.Proof.node q116 q119)
   have q121 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q119 q116) q120
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   have q124 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q5)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q123 q125 (@Cash.Proof.ajs _ _ _ _)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q30) rfl
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q30) rfl
   have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.ajs _ _ q116 _)
   let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   let q132 := Cash.Proof.node q130 q131
   let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
   have q134 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.node q133 q116)
   have q135 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normSub _ _ k m q8 _ _ (@Cash.Proof.normAtom _ _ k) (@Cash.Proof.normNeg _ _ m _ _ (@Cash.Proof.normAtom (Scale.R G) q4 m) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
     (@Cash.Proof.aj _ _ q8 _)) (Cash.Proof.mulR _ _ _ _ _ _ q126 q129 q134)
   have q136 := @Cash.Proof.cLeaf (Scale.R G) q4 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   let q138 := Cash.Proof.node q116 q137
   have q139 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q116 q137) (@Cash.Proof.aj (Scale.R G) q4 q133 q138)
   have q140 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.node q133 q138)
   have q141 := Cash.Proof.normSub _ _ _ _ _ q135 (Cash.Proof.normNeg _ _ _ q92 q136) (Cash.Proof.left1 _ _ _ _ _ q139 q140)
   have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q141 (roll_chord (And.right z) d t0 tb)
   have q143 := Cash.Proof.preR k _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q49)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   have q145 := @Cash.Proof.normMul (Scale.R G) _ q48 k q50 q8 q68 (@Cash.Proof.normAtom (Scale.R G) q4 q48) (@Cash.Proof.normAtom (Scale.R G) q4 k) q144
   have q146 := Cash.Proof.normSub _ _ _ _ _ q145 (@Cash.Proof.normNeg _ _ _ _ q108 q96 q99) (@Cash.Proof.ajs (Scale.R G) q4 q68 q108)
   have q147 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q146 h
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q98) (@Eq.refl Bool true)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q67) (@Eq.refl Bool true)
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
   let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj (Scale.R G) q4 q150 q151)
   let q153 := Cash.Proof.node q137 q151
   have q154 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q137 q151) (@Cash.Proof.aj (Scale.R G) q4 q116 q153)
   let q155 := Cash.Proof.node q150 q133
   let q156 := Cash.Proof.node q116 q153
   have q157 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q133 q150) q154 (@Cash.Proof.aj (Scale.R G) q4 q155 q156)
   have q158 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.node q155 q156)
   have q159 := Cash.Proof.hadd _ _ _ _ _ q142 (Cash.Proof.heqMul _ _ _ q147 q152) (Cash.Proof.left1 _ _ _ _ _ q157 q158)
   let q160 := Cash.Proof.node q117 q150
   have q161 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q117 q150) (@Cash.Proof.aj (Scale.R G) q4 q160 q133)
   have q162 := @Cash.Proof.aLeaf (Scale.R G) q4 q34 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q163 := Cash.Proof.leaf ⟨2, 0, 0⟩ q34
   have q164 := Cash.Proof.left0 _ _ _ _ _ q162 (@Cash.Proof.aj (Scale.R G) q4 q163 q119)
   let q165 := Cash.Proof.node q163 q119
   have q166 := Cash.Proof.right0 _ _ _ _ _ q164 (@Cash.Proof.aj (Scale.R G) q4 q165 q153)
   let q167 := Cash.Proof.node q160 q133
   let q168 := Cash.Proof.node q165 q153
   have q169 := Cash.Proof.both _ _ _ _ _ _ _ q161 q166 (@Cash.Proof.aj (Scale.R G) q4 q167 q168)
   have q170 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.node q167 q168)
   have q172 := @Cash.Proof.cLeaf (Scale.R G) q4 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @Cash.Proof.right1 (Scale.R G) _ q163 q119 q107 Cash.Proof.z q163 q172 (@Cash.Proof.azr (Scale.R G) q4 q163)
   have q174 := @Cash.Proof.left1 (Scale.R G) _ q103 q105 q137 Cash.Proof.z q103 q136 (@Cash.Proof.azr (Scale.R G) q4 q103)
   let q175 := Cash.Proof.node q103 q151
   have q176 := @Cash.Proof.right0 (Scale.R G) _ q137 q151 q106 q103 q175 q174 (@Cash.Proof.aj (Scale.R G) q4 q103 q151)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q173 q176 (@Cash.Proof.aj (Scale.R G) q4 q163 q175)
   have q178 := @Cash.Proof.cLeaf (Scale.R G) q4 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q179 := @Cash.Proof.right1 (Scale.R G) _ q117 q150 q108 Cash.Proof.z q117 q178 (@Cash.Proof.azr (Scale.R G) q4 q117)
   let q180 := Cash.Proof.node q117 q133
   have q181 := @Cash.Proof.right0 (Scale.R G) _ q160 q133 q108 q117 q180 q179 (@Cash.Proof.aj (Scale.R G) q4 q117 q133)
   let q182 := Cash.Proof.node q163 q175
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q177 (@Cash.Proof.aj (Scale.R G) q4 q180 q182)
   have q184 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.node q180 q182)
   have q186 := @Cash.Proof.cLeaf (Scale.R G) q4 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q187 := Cash.Proof.right1 _ _ _ _ _ q186 (@Cash.Proof.azr (Scale.R G) q4 q117)
   have q188 := @Cash.Proof.aLeaf (Scale.R G) q4 q34 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q189 := @Cash.Proof.cLeaf (Scale.R G) q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf (Scale.R G) q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := @Cash.Proof.both (Scale.R G) _ q80 q68 q103 q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q189 q190 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q192 := @Cash.Proof.both (Scale.R G) _ q35 q86 q163 q175 q116 Cash.Proof.z q116 q188 q191 (@Cash.Proof.azr (Scale.R G) q4 q116)
   let q193 := Cash.Proof.node q117 q116
   have q194 := @Cash.Proof.both (Scale.R G) _ q82 q88 q180 q182 q117 q116 q193 q187 q192 (@Cash.Proof.aj (Scale.R G) q4 q117 q116)
   have q195 := @Cash.Proof.cLeaf (Scale.R G) q4 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := @Cash.Proof.left1 (Scale.R G) _ q62 q61 q130 Cash.Proof.z q62 q195 (@Cash.Proof.azr (Scale.R G) q4 q62)
   have q197 := @Cash.Proof.right0 (Scale.R G) _ q130 q131 q66 q62 (Cash.Proof.node q62 q131) q196 (@Cash.Proof.aj (Scale.R G) q4 q62 q131)
   have q198 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q62 q131) q193
   have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q42 (@Cash.Proof.aj (Scale.R G) q4 q11 q13)
   have q206 := fun (q203 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q204 q203
   have q208 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) q42 (@Cash.Proof.azl (Scale.R G) q4 q13)
   have q210 := fun (q207 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q208 q207
   have q211 := And.right (@Cash.Rules.max_rule (Scale.R G) q4 t 0)
   have q216 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q217 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q216 (@Cash.Proof.azr (Scale.R G) q4 q11)
   have q218 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q217 t0
   have q219 := Cash.Proof.right0 _ _ _ _ _ q16 (@Cash.Proof.azl (Scale.R G) q4 q51)
   have q221 := fun (q202 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q70 q51)) => have q214 := (fun (q212 : Cash.Proof.Holds Cash.Proof.Kind.eq q14) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q14 _ _ q212 q202
     (@Cash.Proof.both _ _ q11 q13 q70 q51 _ _ _ q16 q45 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z))) :); have q215 := (Or.resolve_left (Or.imp q206 q210 (And.right q211)) q214 :);
     have q220 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q215 (Cash.Proof.hadd _ _ _ _ _ q218 q202 q219) q45 :); (Cash.Proof.hfalse q220 :)
   let q226 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q227 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q48) q216 (@Cash.Proof.azr (Scale.R G) q4 q50)
   have q228 := And.right (@Cash.Rules.max_rule (Scale.R G) q4 q47 0)
   have q229 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q227 (And.left q228)
   have q230 := @Cash.Proof.cLeaf (Scale.R G) q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q233 := @Cash.Proof.right1 (Scale.R G) _ q150 q133 q82 Cash.Proof.z q150 q186 (@Cash.Proof.azr (Scale.R G) q4 q150)
   have q234 := @Cash.Proof.cLeaf (Scale.R G) q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q235 := @Cash.Proof.left0 (Scale.R G) _ q35 q119 q116 Cash.Proof.z q119 q234 (@Cash.Proof.azl (Scale.R G) q4 q119)
   let q236 := Cash.Proof.node q80 q137
   have q237 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q80 q137) (@Cash.Proof.aj (Scale.R G) q4 q236 q151)
   let q238 := Cash.Proof.node q236 q151
   have q239 := Cash.Proof.both _ _ _ _ _ _ _ q235 q237 (@Cash.Proof.aj (Scale.R G) q4 q119 q238)
   let q240 := Cash.Proof.node q119 q238
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q233 q239 (@Cash.Proof.aj (Scale.R G) q4 q150 q240)
   let q242 := Cash.Proof.node q150 q240
   have q243 := Cash.Proof.right1 _ _ _ _ _ q241 (@Cash.Proof.aj (Scale.R G) q4 q132 q242)
   have q245 := Cash.Proof.both _ _ _ _ _ _ _ q78 q136 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q246 := @Cash.Proof.right0 (Scale.R G) _ q236 q151 q106 Cash.Proof.z q151 q245 (@Cash.Proof.azl (Scale.R G) q4 q151)
   have q247 := @Cash.Proof.both (Scale.R G) _ q107 q106 q119 q238 Cash.Proof.z q151 q151 q172 q246 (@Cash.Proof.azl (Scale.R G) q4 q151)
   have q248 := @Cash.Proof.both (Scale.R G) _ q108 q109 q150 q240 Cash.Proof.z q151 q151 q178 q247 (@Cash.Proof.azl (Scale.R G) q4 q151)
   have q249 := @Cash.Proof.right1 (Scale.R G) _ q132 q242 (Cash.Proof.node q108 q109) q151 (Cash.Proof.node q132 q151) q248 (@Cash.Proof.aj (Scale.R G) q4 q132 q151)
   have q251 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 tb
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q124 rfl
   have q254 := Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@Cash.Proof.ajs (Scale.R G) q4 q26 q61)
   have q255 := @Cash.Proof.cLeaf (Scale.R G) q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ q195 q255 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q257 := @Cash.Proof.right0 (Scale.R G) _ q132 q151 (Cash.Proof.node q61 q26) Cash.Proof.z q151 q256 (@Cash.Proof.azl (Scale.R G) q4 q151)
   have q264 := fun (q262 : max q47 0 = q47) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q47 q48 _ q226 _ q43 (@Cash.Proof.normNeg _ _ q48 q50 q226 (@Cash.Proof.normAtom (Scale.R G) q4 q48) q230)
     (@Cash.Proof.aj _ _ _ q226)) q262
   have q266 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q48) q230
   have q267 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) q266 (@Cash.Proof.azl (Scale.R G) q4 q226)
   have q269 := fun (q265 : max q47 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q267 q265
   have q271 := @Cash.Proof.cLeaf (Scale.R G) q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := Cash.Proof.mulL _ _ _ _ _ _ q74 q115 (@Cash.Proof.ajs (Scale.R G) q4 q82 q117)
   have q276 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q49)
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q276 rfl
   let q278 := Cash.Proof.node q117 q82
   let q279 := Cash.Proof.pre m 1 q49
   let q280 := Cash.Proof.leaf ⟨0, 1, 0⟩ q279
   have q281 := Cash.Proof.mulL _ _ _ _ _ _ q275 q277 (@Cash.Proof.ajs (Scale.R G) q4 q278 q280)
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q279) (@Eq.refl Bool true)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q36) (@Eq.refl Bool true)
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q81) rfl
   let q285 : (Scale.R G) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
   let q286 := Cash.Proof.node q37 q133
   have q287 := @Cash.Proof.mulL (Scale.R G) _ q117 q82 q285 q37 q133 q286 q283 q284 (@Cash.Proof.aj (Scale.R G) q4 q37 q133)
   let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   have q289 := Cash.Proof.mulL _ _ _ _ _ _ q282 q287 (@Cash.Proof.aj (Scale.R G) q4 q288 q286)
   have q291 := Cash.Proof.mulL _ _ _ _ _ _ q128 q33 (@Cash.Proof.ajs (Scale.R G) q4 q133 q37)
   have q292 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulL _ _ _ q13 q8 q130 q28 _ q125 q24 (@Cash.Proof.ajs _ _ q130 q28)) q291 (@Cash.Proof.aj _ _ _ q286)
   have q293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q143 rfl
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q276 rfl
   have q295 := @Cash.Proof.mulR (Scale.R G) _ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 Cash.Proof.eps)) q226 q151 q288 (Cash.Proof.node q288 q151) q293 q294 (@Cash.Proof.ajs (Scale.R G) q4 q151 q288)
   let q296 := Cash.Proof.node q28 q130
   have q297 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q296 q288) (Cash.Proof.node q286 q151)
   have q298 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q296 q288) (@Cash.Proof.aj (Scale.R G) q4 q286 q151) q297
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q27) (@Eq.refl Bool true)
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q60) rfl
   have q302 := @Cash.Proof.mulL (Scale.R G) _ q28 q130 q285 q62 q61 q66 q300 q301 (@Cash.Proof.aj (Scale.R G) q4 q62 q61)
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q279) rfl
   let q304 := Cash.Proof.node q66 q280
   have q305 := @Cash.Proof.mulL (Scale.R G) _ q296 q288 q285 q66 q280 q304 q302 q303 (@Cash.Proof.aj (Scale.R G) q4 q66 q280)
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q36) rfl
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q81) rfl
   have q308 := @Cash.Proof.mulL (Scale.R G) _ q37 q133 q285 q117 q82 q278 q306 q307 (@Cash.Proof.aj (Scale.R G) q4 q117 q82)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q67) rfl
   let q310 := Cash.Proof.node q278 q68
   have q311 := @Cash.Proof.mulL (Scale.R G) _ q286 q151 q285 q278 q68 q310 q308 q309 (@Cash.Proof.aj (Scale.R G) q4 q278 q68)
   have q312 := Cash.Proof.mulL _ _ _ _ _ _ q305 q311 (@Cash.Proof.aj (Scale.R G) q4 q304 q310)
   have q313 := @Cash.Proof.cLeaf (Scale.R G) q4 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q314 := @Cash.Proof.right1 (Scale.R G) _ q66 q280 q288 Cash.Proof.z q66 q313 (@Cash.Proof.azr (Scale.R G) q4 q66)
   have q315 := @Cash.Proof.cLeaf (Scale.R G) q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q316 := @Cash.Proof.cLeaf (Scale.R G) q4 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q317 := @Cash.Proof.both (Scale.R G) _ q37 q133 q117 q82 Cash.Proof.z Cash.Proof.z Cash.Proof.z q315 q316 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q318 := @Cash.Proof.right0 (Scale.R G) _ q278 q68 q286 Cash.Proof.z q68 q317 (@Cash.Proof.azl (Scale.R G) q4 q68)
   have q319 := @Cash.Proof.both (Scale.R G) _ q288 q286 q304 q310 q66 q68 (Cash.Proof.node q66 q68) q314 q318 (@Cash.Proof.aj (Scale.R G) q4 q66 q68)
   have q322 := @Cash.Proof.cLeaf (Scale.R G) q4 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q323 := @Cash.Proof.both (Scale.R G) _ q28 q26 q62 q131 Cash.Proof.z Cash.Proof.z Cash.Proof.z q322 q255 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q23 rfl
   have q325 := @Cash.Proof.mulL (Scale.R G) _ q70 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q26 q28 (Cash.Proof.node q28 q26) q252 q324 (@Cash.Proof.ajs (Scale.R G) q4 q26 q28)
   have q330 := fun (q1 : ¬(B - t) * m ≤ Sub.dim q2) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q76 q79 q84) (Cash.Proof.negLE _ _ _ q1) :); have q223 := (fun
     (q7 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) => have q91 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q55 q69) q85 (Cash.Proof.left1 _ _ _ _ _ q89 q90) :); have q201 := (fun
     (q9 : Cash.Proof.Holds Cash.Proof.Kind.ge q14) => have q20 := (Cash.Proof.heq _ _ q9 q19 (@Cash.Proof.both _ _ q11 q13 _ _ _ _ _ q16 (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) (@Cash.Proof.azl _ _ _)) :);
     have q122 := (Cash.Proof.hadd _ _ _ _ _ q113 (Cash.Proof.heqMul _ _ _ q20 q118) q121 :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q122 q159 (Cash.Proof.right1 _ _ _ _ _ q169 q170) :);
     have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q112 q171 (Cash.Proof.right1 _ _ _ _ _ q183 q184) :); have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q91 q185
     (Cash.Proof.both _ _ _ _ _ _ _ q197 q194 q198) :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q20 q39) q199 (@Cash.Proof.both _ _ _ _ _ q193 _ _ _ (@Cash.Proof.both _ _ q28 q26 q62 q131 _ _ _
     (@Cash.Proof.cLeaf _ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.both _ _ q37 q35 q117 q116 _ _ _ (@Cash.Proof.cLeaf _ _ q36 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q200 :) :); (Or.elim
     (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) q201 q221 :) :); have q232 := (Cash.Proof.hadd _ _ _ _ _ q85 q113
     (@Cash.Proof.left1 _ _ q82 _ q119 _ _ (@Cash.Proof.left0 _ _ q35 q80 q119 _ _ (@Cash.Proof.aj _ _ q35 q119) (@Cash.Proof.aj _ _ _ q80)) (@Cash.Proof.aj _ _ q82 _)) :);
     have q244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q232 q159 q243 :); have q250 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q244 q249 :); have q329 := (fun (q224 : Cash.Proof.Holds Cash.Proof.Kind.gt
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q258 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q251 q224 q254) q250 q257 :); have q260 := (fun
     (q225 : Cash.Proof.Holds Cash.Proof.Kind.ge q226) => have q231 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q229 q225 q230) q144 :); have q259 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q231 q258 q190 :);
     (Cash.Proof.hfalse q259 :) :); have q327 := (fun (q261 : Cash.Proof.Holds Cash.Proof.Kind.gt q50) => have q273 := (fun (q270 : Cash.Proof.Holds Cash.Proof.Kind.eq q226) => Cash.Proof.hfalse
     (Cash.Proof.hadd _ _ _ _ _ q270 q261 q271) :); have q274 := (Or.resolve_right (Or.imp q264 q269 (And.right q228)) q273 :); have q290 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q274 q281) q289 :);
     have q299 := (Cash.Proof.heqMul _ _ _ q274 (Cash.Proof.mulL _ _ _ _ _ _ q292 q295 q298) :); have q320 := (Cash.Proof.hadd _ _ _ _ _ q290 (Cash.Proof.heqMul _ _ _ q299 q312) q319 :);
     have q321 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q320 q250 (@Cash.Proof.both _ _ q66 q68 q132 q151 _ _ _ q197 q190 (@Cash.Proof.azr _ _ _)) :);
     have q326 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q19 q224 q325) q321 q323 :); (Cash.Proof.hfalse q326 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q271) q260 q327 :) :);
     (Or.elim (Cash.Proof.branchWeak _ _ q6) q223 q329 :)
   exact Classical.byContradiction q330)

/-- Prefix quotient or any realization. -/
theorem Free.image_prefix (u : U.Free B m) {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B)
    (f : X ⟶ₕ Y) (e : U ⊓ f.ker = U.roll t) :
    (f.image U).Free t m := by
  apply free_of_interval t0
  intro r r0 rt
  have eq : U.roll r ⊓ f.ker = U.roll t :=
    le_antisymm ((inf_le_inf_right _ (roll_le_self ..)).trans (le_of_eq e))
      (le_inf (roll_anti U rt) (by rw [← e]; exact inf_le_right))
  rw [dim_roll_image,leak,eq,u.dim_roll,u.dim_roll]
  rw [max_eq_left t0,max_eq_left r0,max_eq_left (sub_nonneg.mpr tb),
    max_eq_left (sub_nonneg.mpr (rt.trans tb))]
  ring

theorem Free.proj_prefix (u : U.Free B m) (h : X.Free B k)
    {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B) :
    ((X.rollIm t).proj.image U).Free t m :=
  u.image_prefix t0 tb _ (by rw [proj_ker,u.inf_rollIm h])

end Obj.Sub

theorem Obj.Free.quo_prefix (h : X.Free B m) {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B) :
    (X.rollIm t).quo.Free t m := by
  have := h.proj_prefix h t0 tb
  rwa [Hom.image_top,(X.rollIm t).proj_surjective.range] at this

end OAI.NumberTheory.RankCircuits.HX
