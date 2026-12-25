-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.BandCost
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flying

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Filter NumberField

theorem single
    (P : Setup F S) [Laws P] [Gaussian P]
    (ι : K →+* F) (g : ℝ) (hg : 10 ≤ g) :
    ∀ᶠ v in atTop,
      ∀ (b : Band), b.b ≤ 2*b.a → ∃ x : Batch P K, Sealed ι b 1 (v+g+1) x ∧
        HR.vol K v - b.ell - 5 * dimℚ K * exp (-g) ≤ x.e ∧
        x.h ≤ b.feeG v + 100 / b.a * exp (-g) := by
  obtain ⟨B,_,coupon⟩ := Gaussian.coupon (P := P) ι
  filter_upwards [eventually_ge_atTop (B+g)] with v hv b hb
  let L := Fin (HR.spanN g)
  have : Nonempty L := ⟨⟨0,HR.spanN_pos g⟩⟩
  obtain ⟨s,alphabet,use⟩ := coupon (L := L) (fun _ : Unit => b) (fun _ => v)
    (fun _ _ => g) (fun _ => hb) (fun _ _ => hg) (fun _ _ => rfl)
    (fun _ _ => by simp [L]) (fun _ _ => hv)
  let z : Unit → L → Unit → 𝓞 K := fun _ _ _ => 0
  obtain ⟨d,r⟩ := use z

  clear coupon use
  let X (a : Coupon.Symbols s Unit) (i : L) := Coupon.reading z () i a
  have xval a i : X a i = (a.2 ()).val i := zero_add _
  let x : Batch.On P K L := ⟨_,d,X,by
    intro a b e
    refine Prod.ext (Subsingleton.elim ..) (funext fun _ => Subtype.ext (funext fun i => ?_))
    simpa only [xval] using congrFun e i⟩
  refine ⟨x.batch,⟨fun i => PowerTag.one_iff.mpr (r.tag () i),?_⟩,?_,?_⟩
  · intro a i σ
    change |har σ (X a i)| ≤ _
    rw [xval]
    exact ((alphabet ()).bound (a.2 ()).property σ i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := rexp (v + g)
                                                                 let q3 := rexp (v + g + 1)
                                                                 let q4 := q3 / 2
                                                                 let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 let q7 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                                 let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                 let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                 let q10 := Cash.Proof.leaf ⟨1, 0, 1⟩ q9
                                                                 let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                                 let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                 let q13 := Cash.Proof.node q8 q12
                                                                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q9) (@Eq.refl Bool true)
                                                                 have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v + g + 1)))
                                                                 have q16 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q10 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q14
                                                                   (Cash.L.packD _ _ q15)
                                                                 have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q17
                                                                 have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q18 q14
                                                                 have q20 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                 let q21 := Cash.Proof.leaf ⟨0, 1, 1⟩ q9
                                                                 have q22 := @Cash.Proof.normNeg ℝ _ q4 q10 q21 (Eq.trans (@Cash.Rules.div_rule ℝ q6 q3 2) q19) q20
                                                                 have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q22 (@Cash.Proof.aj ℝ _ _ q21)
                                                                 let q25 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                 have q26 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q27 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                 let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                                 let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                                                 have q30 := @Cash.Proof.both ℝ _ q28 q21 q29 q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q27 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q31 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))
                                                                 have q32 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q33 := @Cash.Proof.left0 ℝ _ q29 q10 q28 Cash.Proof.z q10 q32 (@Cash.Proof.azl ℝ q6 q10)
                                                                 have q34 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                 have q36 := Cash.Proof.left0 _ _ _ _ _ q34 (@Cash.Proof.azl ℝ q6 q35)
                                                                 have q37 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q38 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                 have q40 := @Cash.Proof.both ℝ _ q8 q12 q39 q35 Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q44 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                                                 have q45 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                 have q46 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q47 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                 have q48 := Cash.L.log2Upper _ _ q45 (Cash.Proof.left1 _ _ _ _ _ q46 q47)
                                                                 have q49 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q50 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                 have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q50 rfl
                                                                 have q52 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have q53 := Cash.L.posScaleD _ _ _ 1 q44 q52 (Cash.L.packD _ _ q48)
                                                                 have q54 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                   (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q53
                                                                 have q55 := @Cash.Proof.hpos ℝ q6 (⟨1063470849632879, 0, 49999999⟩) rfl
                                                                 have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q50 rfl
                                                                 have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have q59 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q39 _ (@Cash.Proof.normAdd ℝ _ v g _ _ _ (@Cash.Proof.normAtom ℝ _ v)
                                                                   (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ q8 q39 (@Cash.Proof.normAtom ℝ q6 (log q2)) q37) (@Cash.Proof.ajs ℝ _ _ q39)) (And.right
                                                                   (Cash.L.Rules.exp (v + g)))
                                                                 let q60 := Cash.Proof.pre v 1 Cash.Proof.eps
                                                                 have q61 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 let q62 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                 have q63 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q64 := Cash.Proof.both _ _ _ _ _ _ _ q61 q63 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q65 := Cash.Proof.both _ _ _ _ _ _ _ q34 q64 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 let q66 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                                                 have q67 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q8 q66) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q65 (Cash.L.packD _ _ q59))
                                                                 have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                                 have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q60) rfl
                                                                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q62) rfl
                                                                 have q71 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
                                                                 let q72 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
                                                                 have q73 := Cash.Proof.mulL _ _ _ _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) (@Cash.Proof.aj ℝ q6 q39 q72)
                                                                 have q74 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q55 q58) (Cash.Proof.heqMul _ _ _ q67 q73) (@Cash.Proof.both ℝ _ _ _ q39 q72 _ _ _
                                                                   (@Cash.Proof.aj ℝ _ _ q39) (@Cash.Proof.aj ℝ _ _ q72) (@Cash.Proof.aj ℝ _ _ _))
                                                                 let q76 := log q3
                                                                 let q77 := Cash.Proof.pre q76 1 Cash.Proof.eps
                                                                 let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                                                 let q79 := Cash.Proof.node q78 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                 have q80 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q76)
                                                                 have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q82 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q45 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q81 q46
                                                                 have q83 := @Cash.Proof.aj ℝ q6 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 have q84 := @Cash.Proof.cLeaf ℝ q6 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q85 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q86 := @Cash.Proof.left1 ℝ _ q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                   ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q35 q85 (@Cash.Proof.azr ℝ q6 q35)
                                                                 have q87 := Cash.Proof.both _ _ _ _ _ _ _ q84 q86 (@Cash.Proof.azl ℝ q6 q35)
                                                                 have q88 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q80 q82 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q10) q14 q83 q87
                                                                 have q90 := fun (q75 : Cash.L.D q79 3) => Cash.L.orClash _ _ _ _ q88 (@Cash.L.posScaleD ℝ _ _ q10 _ 3 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q14 (@Cash.L.weaken ℝ _ _ 1 3
                                                                   (@Eq.refl Bool true) (Cash.L.packD _ _ q15))) (@Cash.L.negD ℝ _ q79 _ 3 (@Cash.Proof.both ℝ _ q78 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q77 _ _ (@Eq.refl Bool true))
                                                                   (@Cash.Proof.both ℝ _ q12 _ q35 _ _ _ _ q38 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q75)
                                                                 have q91 := @Cash.L.unpackD ℝ q6 q79 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
                                                                 have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q77) (@Eq.refl Bool true)
                                                                 have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) (@Eq.refl Bool true)
                                                                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                                                 have q95 := @Cash.Proof.aj ℝ q6 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                                                                 have q97 := @Cash.Proof.aj ℝ q6 q96 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                 have q98 := Cash.Proof.mulL _ _ _ _ _ _ q92 (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95) q97
                                                                 have q99 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                                                 have q100 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                 have q101 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 have q102 := Cash.L.log2Lower _ _ q45 (Cash.Proof.left0 _ _ _ _ _ q100 q101)
                                                                 have q103 := Cash.Proof.both _ _ _ _ _ _ _ q100 q85 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q50 rfl
                                                                 have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have q107 := Cash.L.posScaleD _ _ _ 2 q99 q106 (Cash.L.negD _ _ 1 q103 (Cash.L.packD _ _ q102))
                                                                 have q108 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q109 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                   (⟨50000000, 0, 34657358⟩) rfl
                                                                 have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q111 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                   (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q110 q107)
                                                                 have q112 := @Cash.Proof.hpos ℝ q6 (⟨1063470799632879, 0, 49999999⟩) rfl
                                                                 have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q114 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q50 rfl
                                                                 have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ _ _)
                                                                 have q116 := @Cash.Proof.cLeaf ℝ q6 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q117 := @Cash.Proof.normNeg ℝ _ q76 q78 q96 (@Cash.Proof.normAtom ℝ q6 q76) q116
                                                                 have q118 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 v) (@Cash.Proof.normAtom ℝ q6 g) q71
                                                                 have q119 := @Cash.Proof.ajs ℝ q6 q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                 have q120 := Cash.Proof.normAdd _ _ _ _ _ q118 (@Cash.Proof.normOne ℝ q6) q119
                                                                 have q121 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q96
                                                                 have q122 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q96) q72
                                                                 have q123 := Cash.Proof.normSub _ _ _ _ _ q120 q117 (Cash.Proof.left0 _ _ _ _ _ q121 q122)
                                                                 have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q123 (And.right (Cash.L.Rules.exp (v + g + 1)))
                                                                 have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q60) rfl
                                                                 have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q62) rfl
                                                                 have q127 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                                                 have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                 have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q77) rfl
                                                                 have q130 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78
                                                                 let q131 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78
                                                                 have q132 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q96 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                   ⟨0, 1, 0⟩ Cash.Proof.eps) q78 q131 q128 q129 q130
                                                                 have q133 := Cash.Proof.mulL _ _ _ _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q127) (@Cash.Proof.aj ℝ q6 q131 q66)
                                                                 have q134 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q124)) q133
                                                                 have q135 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 1063470799632879, 49999999⟩) (⟨0, 1, 0⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
                                                                 have q136 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) q78
                                                                 let q137 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) q78
                                                                 have q138 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78 (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                   ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) q137 q135 q136
                                                                 have q139 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q66
                                                                 have q140 := @Cash.Proof.aj ℝ q6 q137 (Cash.Proof.node (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q66)
                                                                 have q141 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q111 q112 q115) q134 (Cash.Proof.both _ _ _ _ _ _ _ q138 q139 q140)
                                                                 have q142 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps)
                                                                 have q143 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨30685281, 0, 0⟩)
                                                                   (⟨30685282, 0, 0⟩) rfl
                                                                 have q144 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨30685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q66
                                                                 let q145 := Cash.Proof.node (Cash.Proof.leaf ⟨30685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q66
                                                                 have q146 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q143 q144) (@Cash.Proof.aj ℝ q6 q35 q145)
                                                                 have q147 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node q35 q145)
                                                                 have q148 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q84 q142) q146 q147
                                                                 have q149 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q91 q98) q141 q148
                                                                 have q150 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
                                                                 have q151 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) q39 (Cash.Proof.leaf
                                                                   ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q39 q150 (@Cash.Proof.azl ℝ q6 q39)
                                                                 have q152 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685282, 0, 0⟩) rfl
                                                                 have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q64 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                 have q154 := Cash.Proof.right1 _ _ _ _ _ q153 (@Cash.Proof.azr ℝ q6 q35)
                                                                 have q155 := Cash.Proof.both _ _ _ _ _ _ _ q151 q154 (@Cash.Proof.aj ℝ q6 q39 q35)
                                                                 have q156 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q74 q149 q155
                                                                 have q158 := fun (q1 : ¬q2 ≤ q4) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (fun (q5 : Cash.L.D q13 6) =>
                                                                   Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q10) q31 q33 q36 _ _ 2 5 q16 (@Cash.L.topD ℝ q6 q28) (Cash.L.negD _ _ 1 q30
                                                                   (Cash.L.packD _ _ q24)) (Cash.L.negD _ _ _ q40 q5) (@Eq.refl Bool true) :); have q43 := (@Cash.L.unpackD ℝ q6 q13 Cash.Proof.Kind.gt (Cash.L.refute _ _ q42) :);
                                                                   have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q156 q40 :); (Cash.Proof.hfalse q157 :)
                                                                 exact Classical.byContradiction q158))
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_e]
    change _ ≤ d.e
    rw [r.e]
    have size := (alphabet ()).size
    simp [Embeddings.card] at size ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     have q3 := @to_charZero _ _ qi2
     have q7 := fun (q1 : ¬Nat.cast (Fintype.card L) * (HR.vol K v - Band.ell b - 5 * Nat.cast (finrank ℚ K) * rexp (-g)) ≤ log (Nat.cast (Finset.card (s PUnit.unit))) - Nat.cast (Fintype.card L) * Band.ell b) =>
       have q4 : ((Nat.cast (Fintype.card L) * (HR.vol K v - 5 * (Nat.cast (finrank ℚ K) * rexp (-g)))) : ℝ) ≤ (log (Nat.cast (Finset.card (s PUnit.unit)))) := (size :);
       have q5 : ((log (Nat.cast (Finset.card (s PUnit.unit))) - Nat.cast (Fintype.card L) * Band.ell b) : ℝ) < (Nat.cast (Fintype.card L) * (HR.vol K v - Band.ell b - 5 * Nat.cast (finrank ℚ K) * rexp (-g))) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_h]
    have h := r.liquid 1 (by norm_num) (fun _ => id) (fun _ _ _ => ⟨fun _ => 0,by simp [z,(exp_pos _).le]⟩)
    apply ((d.ht_le _).trans h).trans
    simp [Config.rangeLog,Embeddings.card, wt, inv_mul_cancel_left₀ (show dimℚ K ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                                         rename_i qi1 qi2 _ _ _
                                                                                         have q2 := @to_charZero _ _ qi2
                                                                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                         have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         have q5 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (finrank ℚ K))
                                                                                         have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have q7 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                                                                                         have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                                                                         have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                                                         have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q11
                                                                                         have q13 := Cash.Proof.normSub _ _ _ _ _ q5 q12 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                         have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (@deg_one _ _ qi2)
                                                                                         have q15 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q11 q4 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                         have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q14))
                                                                                         have q20 := fun (q1 : @Not (@Ne ℝ (Nat.cast (finrank ℚ K)) 0)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8
                                                                                           (Classical.byContradiction q1) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw)
                                                                                                                                 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                                                                                                 (@Cash.Proof.azr ℝ _ _) 4 1 5 _ (Cash.L.negD _ _ 4 q4 (Cash.L.packD _ _ q9)) q10 q18
                                                                                                                                 (@Cash.L.topD ℝ _ _) rfl :)
                                                                                         exact Classical.byContradiction q20))]

namespace Wing

set_option maxHeartbeats 4000000 in
theorem low_cost (t : Wing) (x : Batch P K) {v g : ℝ}
    (e : HR.vol K v - t.b.ell - 5 * dimℚ K * exp (-g) ≤ x.e)
    (h : x.h ≤ t.b.feeG v + 100 / t.b.a * exp (-g)) :
    t.low.cost x ≤ t.a * t.b.target K + 210 * exp (-g) := by
  rw [Band.feeG_eq _ K] at h
  generalize HR.vol K v - t.b.ell = V at *
  rw [cost, low_q, Wing.h, Wing.e]
  change t.a * x.h / (1:ℕ) - t.p * (x.e / (dimℚ K * (1:ℕ))) ≤ _
  simp only [Nat.cast_one,mul_one,div_one]
  have e₂ : V/dimℚ K ≤ x.e/dimℚ K + 5 * exp (-g) := by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 qi3 qi4
                                                        have q2 := @to_charZero _ _ qi4
                                                        let q3 : ℝ := Nat.cast (finrank ℚ K)
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                        let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let q7 := q3⁻¹
                                                        let q8 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
                                                        let q9 := Cash.Proof.pre q3 1 (Cash.Proof.pre q7 1 q8)
                                                        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                        let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                        let q12 := Cash.Proof.node q10 q11
                                                        have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) rfl
                                                        have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q3 _ q8 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q8 q8 1 (@Cash.Proof.epsL ℝ q6 q8))) rfl
                                                        let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                        have q16 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q15
                                                        let q18 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                        let q19 := Cash.Proof.pre q3 1 q18
                                                        have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                                                        let q22 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                        have q23 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q23
                                                        have q25 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                        have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q24 q25
                                                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                        have q30 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q31 := Cash.Proof.left0 _ _ _ _ _ q30 (@Cash.Proof.azl ℝ q6 q29)
                                                        have q32 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                        have q33 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q33
                                                        have q35 := @Cash.Proof.ajs ℝ q6 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                        have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q34 q35
                                                        have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (@deg_one _ _ qi4)
                                                        have q38 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q29 _ _ _ _ _ q30 q23 (@Cash.Proof.azl ℝ _ _)) (Cash.L.packD _ _ q37)
                                                        have q39 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q40 := Cash.Proof.both _ _ _ _ _ _ _ q33 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q42 := fun (q28 : Cash.L.D q29 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 q29 _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ _))
                                                          (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q31 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q28 q32 (Cash.L.negD _ _ 6 q40 q38) (@Cash.L.topD ℝ _ _) rfl
                                                        have q43 := @Cash.L.weaken ℝ _ q29 1 3 rfl (Cash.L.refute _ _ q42)
                                                        have q45 := fun (q21 : q3 = 0) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q21 :); have q44 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q27)
                                                          (Cash.L.negD _ _ _ q23 q43) :); (Cash.L.botD _ q44 :)
                                                        have q47 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q18)
                                                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                                        have q49 := @Cash.Proof.normMul ℝ _ q3 q7 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q7) q48
                                                        have q50 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q51 := @Cash.Proof.normNeg ℝ _ (q3 * q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q49 q50
                                                        have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q51 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q56 := fun (q17 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) 3) => have q55 := (fun (q46 : q3 * q7 = 1) =>
                                                          have q53 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q52 q46 :); have q54 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q53) q17 :); (Cash.L.botD _ q54 :) :);
                                                          (Or.elim (And.right (And.right q20)) q45 q55 :)
                                                        have q58 := fun (q5 : Cash.L.D q12 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q13 q14 q16) _ _ 3 (Cash.L.refute _ _ q56) (@Cash.L.topD ℝ _ _)
                                                          (@Cash.L.negD ℝ _ q12 _ 3 (@Cash.Proof.both ℝ _ q10 q11 q15 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q5) rfl
                                                        have q59 := @Cash.L.unpackD ℝ q6 q12 Cash.Proof.Kind.eq (Cash.L.refute _ _ q58)
                                                        have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) (@Eq.refl Bool true)
                                                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
                                                        have q62 := @Cash.Proof.aj ℝ q6 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                        have q63 := Cash.Proof.heqMul _ _ _ q59 (Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62)
                                                        let q65 := Cash.Proof.pre V 1 Cash.Proof.eps
                                                        let q66 := Cash.Proof.pre q7 1 q65
                                                        let q67 := Cash.Proof.leaf ⟨0, 1, 4⟩ q66
                                                        let q68 := Cash.Proof.pre (Batch.e x) 1 q18
                                                        let q69 := Cash.Proof.leaf ⟨1, 0, 4⟩ q68
                                                        let q70 := Cash.Proof.node q67 q69
                                                        let q71 := Cash.Proof.node q10 q70
                                                        have q72 := Cash.Proof.preR (Batch.e x) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q18)
                                                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) q72 rfl
                                                        have q74 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q65)
                                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) q74 rfl
                                                        have q76 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 4⟩ q65) (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q18) q69 q67 q70 q73 q75 (@Cash.Proof.ajs ℝ q6 q69 q67)
                                                        have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q3 q18 q8 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q8 q8 1 (@Cash.Proof.epsL ℝ q6 q8))) rfl
                                                        have q78 := Cash.Proof.mulR _ _ _ _ _ _ q77 q76 (@Cash.Proof.aj ℝ q6 q10 q70)
                                                        have q87 := fun (q84 : q3 ≤ 0) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 q84 :); have q86 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q85) (Cash.L.negD _ _ _ q23
                                                          (Cash.L.refute _ _ q42)) :); (Cash.L.botD _ q86 :)
                                                        have q88 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) 6) => have q83 := (fun (q80 : 0 < q7) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                          (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                          (@Cash.Proof.azr ℝ _ _)) q80 :); have q82 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q81) q79 :); (Cash.L.botD _ q82 :) :); (Or.elim (And.left q20) q83 q87 :)
                                                        let q89 := Cash.Proof.pre q3 1 q8
                                                        have q90 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q89) (@Eq.refl Bool true)
                                                        have q91 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)
                                                        have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) q91 rfl
                                                        have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q6 q65) rfl
                                                        have q94 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 4⟩ q65)
                                                        have q95 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 4⟩ (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                          ⟨0, 1, 4⟩ q65))
                                                        have q96 := Cash.Proof.mulL _ _ _ _ _ _ q90 (Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94) q95
                                                        have q97 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q8)
                                                        have q98 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q97 rfl
                                                        have q99 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q22) rfl
                                                        have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 5) (@Cash.Proof.normAtom ℝ q6 q3) q99
                                                        have q101 := Cash.Proof.normMul _ _ _ _ _ q100 (@Cash.Proof.normAtom ℝ q6 (rexp (-g))) q98
                                                        have q102 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                                        have q103 := @Cash.Proof.normNeg ℝ _ (5 * q3 * rexp (-g)) (Cash.Proof.leaf ⟨5, 0, 0⟩ q89) (Cash.Proof.leaf ⟨0, 5, 0⟩ q89) q101 q102
                                                        have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 V) q103 (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q105 := @Cash.Proof.cLeaf ℝ q6 q89 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                        have q106 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q107 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 5, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨5, 0, 0⟩ q89) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q65) Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Batch.e x)) (Cash.Proof.normNeg _ _ _ q104 q107) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                          (@Cash.Proof.aj ℝ _ _ _))
                                                        have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q108 e
                                                        have q110 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 4⟩) rfl) q96 (Cash.L.packD _ _ q109)
                                                        have q112 := fun (q64 : Cash.L.D q71 2) => Cash.L.Product.conflict _ _ _ q78 _ _ _ (Cash.L.refute _ _ q88) q110 q64 rfl
                                                        have q113 := @Cash.L.unpackD ℝ q6 q71 Cash.Proof.Kind.ge (Cash.L.refute _ _ q112)
                                                        have q114 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q65)
                                                        have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                                        have q116 := @Cash.Proof.normMul ℝ _ V q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (@Cash.Proof.normAtom ℝ q6 V)
                                                          (@Cash.Proof.normAtom ℝ q6 q7) q115
                                                        have q117 := Cash.Proof.preL (Batch.e x) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q18)
                                                        have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                                        have q119 := @Cash.Proof.normMul ℝ _ (Batch.e x) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q68) (@Cash.Proof.normAtom ℝ q6 (Batch.e x)) (@Cash.Proof.normAtom ℝ q6 q7) q118
                                                        have q120 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (Batch.e x) q3) q119
                                                        have q121 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) rfl
                                                        have q122 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 5) (@Cash.Proof.normAtom ℝ q6 (rexp (-g))) q121
                                                        have q123 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) (Cash.Proof.leaf ⟨5, 0, 0⟩ q8)
                                                        have q124 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q125 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                                        have q126 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) (Cash.Proof.leaf ⟨5, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) (Cash.Proof.leaf
                                                          ⟨0, 5, 0⟩ q8) Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q125 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q127 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q120 q122 q123) q126
                                                        have q128 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 V q3) q116) q127 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
                                                        have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q6 q66) (@Eq.refl Bool true)
                                                        have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q6 q68) (@Eq.refl Bool true)
                                                        let q133 := Cash.Proof.leaf ⟨1, 0, 4⟩ q66
                                                        let q134 := Cash.Proof.leaf ⟨0, 1, 4⟩ q68
                                                        have q135 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q6 q133 q134)
                                                        have q136 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q133 q134) q11
                                                        have q138 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                                        have q139 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
                                                        have q140 := @Cash.Proof.both ℝ _ q67 q69 q133 q134 Cash.Proof.z Cash.Proof.z Cash.Proof.z q138 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q141 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q133 q134) q11 q70 Cash.Proof.z q11 q140 (@Cash.Proof.azl ℝ q6 q11)
                                                        have q142 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q6 q10 q11)
                                                        have q145 := fun (q1 : ¬V / q3 ≤ Batch.e x / q3 + 5 * rexp (-g)) => have q129 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q128 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                          have q137 := (Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q129)) (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q135 q130 q136) :);
                                                          have q143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q137 q142 :); have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q143
                                                          (@Cash.Proof.both ℝ _ q15 _ q10 q11 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true))
                                                          (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q144 :)
                                                        exact Classical.byContradiction q145)
  have h₂ : t.a * x.h ≤ t.a * t.b.target K + t.p * (V/dimℚ K) + 200 * exp (-g) := by
    apply (mul_le_mul_of_nonneg_left h t.scale.freq.le).trans
    have u : t.a * (100 / t.b.a * exp (-g)) ≤ 200 * exp (-g) := by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                    let q3 := t.b.a
                                                                    let q4 := rexp (-g)
                                                                    have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                                                                    let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                    let q7 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                                    have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3)) q8
                                                                    let q10 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                                                                    have q11 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q11
                                                                    let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                    have q14 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q13
                                                                    have q15 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q12 q14) (And.right (And.right (Cash.L.Rules.inv q3)))
                                                                    have q16 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q17 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                    let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                    let q21 := Cash.Proof.node q19 q20
                                                                    have q22 := @Cash.L.unpackD ℝ q6 q21 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q18 (Cash.L.packD _ _ q15))
                                                                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                                                    have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                                    have q25 := Cash.Proof.mulL _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ q13 _)
                                                                    let q27 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                                                    let q28 := Cash.Proof.leaf ⟨100, 0, 0⟩ q27
                                                                    let q29 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                                                                    let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                                    let q31 := Cash.Proof.node (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                      (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q13)
                                                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨25, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q33 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                    have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q35 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q36 := Cash.L.assemble _ _ _ _ _ _ q33 q33 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q34 q35
                                                                    have q37 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                                    have q38 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q39 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q40 := Cash.L.assemble _ _ _ _ _ _ q37 q37 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q38 q39
                                                                    have q41 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                      ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q42 := Cash.L.assemble _ _ _ _ _ _ q36 q40 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨25, 0, 0⟩) rfl) q32 q41
                                                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q27) rfl
                                                                    have q44 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _))
                                                                      (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹))
                                                                    have q45 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q19
                                                                    let q46 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q19
                                                                    have q47 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q46
                                                                    have q48 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q49 := Cash.Proof.left1 _ _ _ _ _ q48 (@Cash.Proof.azr ℝ q6 q30)
                                                                    have q50 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                    have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q52 := Cash.Proof.both _ _ _ _ _ _ _ q49 q51 (@Cash.Proof.azr ℝ q6 q30)
                                                                    have q53 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q42 q44 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) q43 (Cash.Proof.left1 _ _ _ _ _ q45 q47) q52
                                                                    have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
                                                                    let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                                    have q57 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
                                                                    have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q59 (@Cash.Proof.azr ℝ q6 q56)
                                                                    let q65 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                    have q66 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q66
                                                                    have q68 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                                                    have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q67 q68
                                                                    have q71 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                      (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.pos t.b)
                                                                    have q73 := fun (q64 : q3 ≤ 0) => have q70 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 q64 :); have q72 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q70)
                                                                      (Cash.L.negD _ _ 1 q66 (Cash.L.packD _ _ q71)) :); (Cash.L.botD _ q72 :)
                                                                    have q74 := fun (q55 : Cash.L.D q56 6) => have q63 := (fun (q58 : 0 < q3⁻¹) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 q58 :);
                                                                      have q62 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q61) q55 :); (Cash.L.botD _ q62 :) :); (Or.elim (And.left q57) q63 q73 :)
                                                                    have q75 := @Cash.L.weaken ℝ _ q56 1 3 rfl (Cash.L.refute _ _ q74)
                                                                    have q76 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100, 0, 0⟩) rfl) q54 q75
                                                                    have q77 := fun (q26 : Cash.L.D q31 3) => Cash.L.orClash _ _ _ _ q53 q76 q26
                                                                    have q78 := @Cash.L.unpackD ℝ q6 q31 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
                                                                    have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q29) (@Eq.refl Bool true)
                                                                    have q80 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                    have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q80 rfl
                                                                    let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                                    have q83 := @Cash.Proof.aj ℝ q6 q82 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q84 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                    have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q84 rfl
                                                                    have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                                                    have q87 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q82 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q46
                                                                    have q88 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q79 q81 q83) (Cash.Proof.mulL _ _ _ _ _ _ q85 q86 q45) q87
                                                                    let q90 := Cash.Proof.pre q4 1 (Cash.Proof.pre t.a 1 q27)
                                                                    let q91 := Cash.Proof.leaf ⟨100, 0, 0⟩ q90
                                                                    let q92 := Cash.Proof.pre (Cash.L.Lg q91) 1 Cash.Proof.eps
                                                                    let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                                                    let q94 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                    let q95 := Cash.Proof.leaf ⟨200, 0, 0⟩ q94
                                                                    let q96 := Cash.Proof.pre (Cash.L.Lg q95) 1 Cash.Proof.eps
                                                                    let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                                                                    let q98 := Cash.Proof.node q93 q97
                                                                    have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q94) rfl
                                                                    have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                      (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                                    have q101 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨200, 0, 0⟩) rfl) q99 (Cash.L.packD _ _ q100)
                                                                    have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 100) (@Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q43
                                                                    have q103 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q27)
                                                                    have q104 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q103 rfl
                                                                    have q105 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 100 q3) q102) (@Cash.Proof.normAtom ℝ q6 q4) q104
                                                                    have q106 := Cash.Proof.preL t.a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q27)
                                                                    have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q106) (@Eq.refl Bool true)
                                                                    have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t.a) q105 q107
                                                                    have q109 := @Cash.Proof.cLeaf ℝ q6 q94 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
                                                                    have q110 := Cash.Proof.mLeaf _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q94) rfl
                                                                    have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 200) (@Cash.Proof.normAtom ℝ q6 q4) q110
                                                                    have q112 := Cash.Proof.normSub _ _ _ _ _ q108 (Cash.Proof.normNeg _ _ _ q111 q109) (@Cash.Proof.aj ℝ _ q91 _)
                                                                    have q114 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
                                                                    have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 200, 0⟩) (⟨1, 0, 99⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q94) rfl
                                                                    have q116 := Cash.Proof.mulL _ _ _ _ _ _ q114 q115 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
                                                                    have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsR ℝ q6 q94) rfl
                                                                    have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ q91 _)
                                                                    have q122 := @Cash.Proof.cLeaf ℝ q6 q94 (⟨0, 200, 0⟩) (⟨200, 0, 0⟩) rfl
                                                                    have q123 := @Cash.Proof.left1 ℝ _ q91 (Cash.Proof.leaf ⟨0, 200, 0⟩ q94) q95 Cash.Proof.z q91 q122 (@Cash.Proof.azr ℝ q6 q91)
                                                                    have q124 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                                                    have q126 := @Cash.Proof.left1 ℝ _ q93 q97 q125 Cash.Proof.z q93 q124 (@Cash.Proof.azr ℝ q6 q93)
                                                                    have q127 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100, 0, 0⟩) rfl) q118 (@Cash.L.topD ℝ _ _)
                                                                    let q133 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                                    let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q133
                                                                    let q135 := Cash.Proof.pre q4 1 q27
                                                                    let q136 := Cash.Proof.leaf ⟨100, 0, 0⟩ q135
                                                                    let q137 := Cash.Proof.pre (Cash.L.Lg q136) 1 Cash.Proof.eps
                                                                    let q138 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                                                    let q139 := Cash.Proof.node q30 (Cash.Proof.node q134 q138)
                                                                    have q140 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                                                    have q141 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q142 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                                                    have q144 := Cash.Proof.left0 _ _ _ _ _ q142 (@Cash.Proof.azl ℝ q6 q143)
                                                                    have q145 := Cash.Proof.both _ _ _ _ _ _ _ q141 q144 (@Cash.Proof.azl ℝ q6 q143)
                                                                    have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q28) q140 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q136) q104
                                                                      (@Cash.Proof.aj ℝ q6 q30 q134) q145
                                                                    have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q135) rfl
                                                                    let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
                                                                    have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                                    have q152 := fun (q148 : Cash.L.D q149 6) => Cash.L.Product.conflict _ _ _ q150 _ 1 _ (Cash.L.refute _ _ q74) (Cash.L.packD _ _ q100) q148 rfl
                                                                    have q153 := @Cash.L.weaken ℝ _ q149 1 3 rfl (Cash.L.refute _ _ q152)
                                                                    have q154 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100, 0, 0⟩) rfl) q147 q153
                                                                    have q155 := @Cash.Proof.cLeaf ℝ q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q156 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q157 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q158 := Cash.Proof.both _ _ _ _ _ _ _ q156 q157 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q159 := Cash.Proof.both _ _ _ _ _ _ _ q155 q158 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q161 := fun (q132 : Cash.L.D q139 3) => Cash.L.orClash _ _ _ _ q146 q154 (Cash.L.negD _ _ _ q159 q132)
                                                                    have q162 := @Cash.L.unpackD ℝ q6 q139 Cash.Proof.Kind.eq (Cash.L.refute _ _ q161)
                                                                    have q163 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                                    let q164 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                                    have q165 := Cash.Proof.right0 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q6 q164 q138)
                                                                    let q166 := Cash.Proof.node q164 q138
                                                                    have q167 := Cash.Proof.both _ _ _ _ _ _ _ q141 q165 (@Cash.Proof.azl ℝ q6 q166)
                                                                    let q168 := Cash.Proof.node q46 q98
                                                                    have q169 := Cash.Proof.left0 _ _ _ _ _ q167 (@Cash.Proof.aj ℝ q6 q166 q168)
                                                                    let q172 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                                                                    let q173 := Cash.Proof.leaf ⟨1, 0, 1⟩ q172
                                                                    let q174 := Cash.Proof.pre (Cash.L.Lg q173) 1 Cash.Proof.eps
                                                                    let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q174
                                                                    let q176 := Cash.Proof.node q20 q175
                                                                    have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q172) rfl
                                                                    have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                                                                    have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t.a) q178 (@Cash.Proof.azr ℝ q6 q179)
                                                                    have q181 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q180 (And.left (span t))
                                                                    have q182 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q177 (Cash.L.packD _ _ q181)
                                                                    have q183 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    have q184 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q185 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q184
                                                                    have q186 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t.a) q185 q177
                                                                    have q187 := @Cash.Proof.cLeaf ℝ q6 q172 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                    have q188 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 t.a 2) q186) q187
                                                                    have q189 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q188 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q190 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q189 (And.left (And.right (span t)))
                                                                    have q191 := @Cash.Proof.cLeaf ℝ q6 q172 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                    have q192 := Cash.Proof.both _ _ _ _ _ _ _ q66 q191 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q193 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
                                                                    have q194 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q195 := Cash.Proof.left0 _ _ _ _ _ q194 (@Cash.Proof.azl ℝ q6 q173)
                                                                    let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q174
                                                                    have q197 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q6 q196)
                                                                    have q198 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                                    have q199 := @Cash.Proof.cLeaf ℝ q6 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q200 := Cash.Proof.both _ _ _ _ _ _ _ q8 q199 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q202 := fun (q171 : Cash.L.D q176 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q173) q193 q195 q197 _ _ 6 1 q182 q198
                                                                      (Cash.L.negD _ _ 5 q192 (Cash.L.packD _ _ q190)) (Cash.L.negD _ _ _ q200 q171) (@Eq.refl Bool true)
                                                                    have q203 := @Cash.L.unpackD ℝ q6 q176 Cash.Proof.Kind.ge (Cash.L.refute _ _ q202)
                                                                    let q205 := Cash.Proof.pre (Cash.L.Lg q179) 1 Cash.Proof.eps
                                                                    let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                                                    let q207 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                                                    let q208 := Cash.Proof.node (Cash.Proof.node q143 q206) q207
                                                                    have q209 := @Cash.Proof.cLeaf ℝ q6 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q210 := Cash.Proof.both _ _ _ _ _ _ _ q157 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q211 := Cash.Proof.left0 _ _ _ _ _ q210 (@Cash.Proof.azl ℝ q6 q93)
                                                                    have q212 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q179) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q136)
                                                                      (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) q107 (@Cash.Proof.ajs ℝ q6 q206 q143) q211
                                                                    let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                                                    have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q106) rfl
                                                                    have q217 := fun (q213 : Cash.L.D q214 6) => Cash.L.Product.conflict _ _ _ q215 1 _ _ (Cash.L.packD _ _ q181) (Cash.L.refute _ _ q152) q213 rfl
                                                                    have q218 := @Cash.L.weaken ℝ _ q214 1 3 rfl (Cash.L.refute _ _ q217)
                                                                    have q219 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨100, 0, 0⟩) rfl) q118 q218
                                                                    have q220 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q221 := @Cash.Proof.cLeaf ℝ q6 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q222 := @Cash.Proof.cLeaf ℝ q6 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q223 := Cash.Proof.both _ _ _ _ _ _ _ q221 q222 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q224 := Cash.Proof.both _ _ _ _ _ _ _ q223 q220 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q226 := fun (q204 : Cash.L.D q208 3) => Cash.L.orClash _ _ _ _ q212 q219 (Cash.L.negD _ _ _ q224 q204)
                                                                    have q227 := @Cash.L.unpackD ℝ q6 q208 Cash.Proof.Kind.eq (Cash.L.refute _ _ q226)
                                                                    let q229 := Cash.Proof.leaf ⟨0, 1, 0⟩ q205
                                                                    let q230 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q229) q196
                                                                    have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q232 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q233 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q33 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q6
                                                                      (⟨2, 0, 0⟩) rfl) q231 q232
                                                                    have q234 := @Cash.Proof.ajs ℝ q6 q206 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q235 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q236 := Cash.Proof.both _ _ _ _ _ _ _ q235 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q237 := Cash.Proof.left0 _ _ _ _ _ q236 (@Cash.Proof.azl ℝ q6 q196)
                                                                    have q238 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q179) q233 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q173) q177 q234 q237
                                                                    have q239 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q177 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q181))
                                                                    have q240 := fun (q228 : Cash.L.D q230 3) => Cash.L.orClash _ _ _ _ q238 q239 q228
                                                                    have q241 := @Cash.L.unpackD ℝ q6 q230 Cash.Proof.Kind.eq (Cash.L.refute _ _ q240)
                                                                    have q242 := @Cash.Proof.left1 ℝ _ q143 q206 q229 Cash.Proof.z q143 q222 (@Cash.Proof.azr ℝ q6 q143)
                                                                    have q243 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143
                                                                    let q244 := Cash.Proof.node q207 q196
                                                                    have q245 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143) q244
                                                                    have q246 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q242 q243) (@Cash.Proof.aj ℝ q6 q207 q196) q245
                                                                    let q248 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      (Cash.Proof.leaf ⟨1, 0, 2⟩ q133)) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 2⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      (Cash.Proof.leaf ⟨0, 1, 2⟩ q96))
                                                                    have q249 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨25, 0, 0⟩) (⟨200, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q250 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                                    have q251 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                    have q252 := Cash.L.assemble _ _ _ _ _ _ q36 q33 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q250 q251
                                                                    have q253 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                      ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q254 := Cash.L.assemble _ _ _ _ _ _ q252 q40 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨25, 0, 0⟩) rfl) q249 q253
                                                                    have q255 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                                    have q256 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134)
                                                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q257 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                    have q258 := Cash.Proof.both _ _ _ _ _ _ _ q257 q142 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q259 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q125
                                                                      (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q125 q50 (@Cash.Proof.azl ℝ q6 q125)
                                                                    have q260 := Cash.Proof.both _ _ _ _ _ _ _ q258 q259 (@Cash.Proof.azl ℝ q6 q125)
                                                                    have q261 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q140 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q95) q110 (Cash.Proof.left0 _ _ _ _ _ q255 q256) q260
                                                                    have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q80 rfl
                                                                    have q263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
                                                                    have q264 := Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ _ _ _)
                                                                    have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 2⟩) (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) q84 rfl
                                                                    have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
                                                                    have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj ℝ _ _ q125)
                                                                    let q268 := Cash.Proof.leaf ⟨0, 1, 0⟩ q133
                                                                    have q269 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q268)
                                                                      (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q125)
                                                                    have q270 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                                                    have q271 := Cash.Proof.both _ _ _ _ _ _ _ q235 q270 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q272 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
                                                                    have q273 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                                    have q274 := Cash.Proof.both _ _ _ _ _ _ _ q272 q273 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q275 := Cash.Proof.both _ _ _ _ _ _ _ q271 q274 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q278 := fun (q247 : Cash.L.D q248 3) => have q276 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q264 q267 q269)
                                                                      (Cash.L.negD _ _ _ q275 q247) :); (Cash.L.orClash _ _ _ _ q261 (@Cash.L.posScaleD ℝ _ _ q95 _ 3 (@Cash.Proof.hpos ℝ q6 (⟨200, 0, 0⟩) rfl) q99 (@Cash.L.weaken ℝ _ _ 1 3
                                                                                                           (@Eq.refl Bool true) (Cash.L.packD _ _ q100))) q276 :)
                                                                    have q279 := @Cash.L.unpackD ℝ q6 q248 Cash.Proof.Kind.eq (Cash.L.refute _ _ q278)
                                                                    have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q80 rfl
                                                                    have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
                                                                    have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ _ _ q268)
                                                                    have q283 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) q84 rfl
                                                                    have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
                                                                    have q285 := Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj ℝ _ _ q125)
                                                                    have q286 := Cash.Proof.heqMul _ _ _ q279 (Cash.Proof.mulL _ _ _ _ _ _ q282 q285 q269)
                                                                    have q287 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q288 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q268
                                                                    let q289 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q268
                                                                    have q290 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q287 q288) (@Cash.Proof.aj ℝ q6 q289 q143)
                                                                    let q291 := Cash.Proof.node q244 q125
                                                                    have q292 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q291
                                                                    have q293 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q244 q125) q292
                                                                    let q294 := Cash.Proof.node q289 q143
                                                                    have q295 := @Cash.Proof.aj ℝ q6 q294 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                      ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q291)
                                                                    have q296 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q227 q241 q246) q286 (Cash.Proof.both _ _ _ _ _ _ _ q290 q293 q295)
                                                                    have q297 := @Cash.Proof.ajs ℝ q6 q20 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    have q298 := @Cash.Proof.right1 ℝ _ q207 q196 q175 Cash.Proof.z q207 q199 (@Cash.Proof.azr ℝ q6 q207)
                                                                    let q299 := Cash.Proof.node q207 q125
                                                                    have q300 := @Cash.Proof.right0 ℝ _ q244 q125 q175 q207 q299 q298 (@Cash.Proof.aj ℝ q6 q207 q125)
                                                                    let q301 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q20
                                                                    have q302 := Cash.Proof.both _ _ _ _ _ _ _ q297 q300 (@Cash.Proof.aj ℝ q6 q301 q299)
                                                                    let q303 := Cash.Proof.node q301 q299
                                                                    have q304 := Cash.Proof.right1 _ _ _ _ _ q302 (@Cash.Proof.aj ℝ q6 q294 q303)
                                                                    have q305 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q203 q296 q304
                                                                    have q306 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q307 := Cash.Proof.both _ _ _ _ _ _ _ q306 q156 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q308 := Cash.Proof.both _ _ _ _ _ _ _ q307 q157 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q309 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q310 := Cash.Proof.both _ _ _ _ _ _ _ q309 q124 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                    have q311 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                    have q312 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q19 (Cash.Proof.leaf
                                                                      ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q20 Cash.Proof.z q21 q21 q311 (@Cash.Proof.aj ℝ q6 q19 q20)
                                                                      (@Cash.Proof.azl ℝ q6 q21)
                                                                    have q313 := Cash.Proof.both _ _ _ _ _ _ _ q312 q310 (@Cash.Proof.azr ℝ q6 q21)
                                                                    have q314 := @Cash.Proof.both ℝ _ q166 q168 q294 q303 Cash.Proof.z q21 q21 q308 q313 (@Cash.Proof.azl ℝ q6 q21)
                                                                    have q317 := fun (q1 : ¬t.a * (100 / q3 * q4) ≤ 200 * q4) => have q113 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q112 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                      have q117 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 99⟩) rfl) q116 (Cash.L.packD _ _ q113) :); have q121 := (Cash.L.posScaleD _ _ _ _
                                                                      (@Cash.Proof.hpos ℝ q6 (⟨100, 0, 0⟩) rfl) q120 q117 :); have q129 := (fun (q89 : Cash.L.D q98 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                      (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q91) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q95) q123 q126 _ _ _ _ q127 q101 q121 q89 (@Eq.refl Bool true) :);
                                                                      have q130 := (@Cash.L.unpackD ℝ q6 q98 Cash.Proof.Kind.gt (Cash.L.refute _ _ q129) :); have q131 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q78 q88) q130
                                                                      (@Cash.Proof.left1 ℝ _ _ q46 q98 _ _ (@Cash.Proof.aj ℝ _ q46 q98) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                      have q170 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q131 q162 q169 :); have q315 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q170 q305 q314 :);
                                                                      have q316 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q22 q25) q315 q18 :); (Cash.Proof.hfalse q316 :)
                                                                    exact Classical.byContradiction q317)
    unfold wt p
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @to_charZero _ _ qi2
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
     have q7 := fun (q1 : ¬t.a * (Band.target t.b K + (Nat.cast (finrank ℚ K))⁻¹ * Band.mu t.b * V + 100 / t.b.a * rexp (-g)) ≤ t.a * Band.target t.b K + t.a * Band.mu t.b * (V / Nat.cast (finrank ℚ K)) + 200 * rexp (-g)) =>
       have q5 : ((t.a * Band.target t.b K + t.a * Band.mu t.b * (V / Nat.cast (finrank ℚ K)) + 200 * rexp (-g)) : ℝ) < (t.a * (Band.target t.b K + (Nat.cast (finrank ℚ K))⁻¹ * Band.mu t.b * V + 100 / t.b.a * rexp
         (-g))) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination u + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  have u : t.p * (5 * exp (-g)) ≤ 10 * exp (-g) := by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                       let q3 := rexp (-g)
                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       let q7 := Cash.Proof.pre (p t) 1 Cash.Proof.eps
                                                       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                       let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                       let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                       let q11 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have q12 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                       have q13 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q6 q8)
                                                       have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) q15 (@Cash.Proof.azr ℝ q6 q8)
                                                       have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (And.left (price t))
                                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                       have q19 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                       have q20 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q18 q19
                                                       have q21 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q22 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q24 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) q24
                                                       have q26 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                       have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q25 q26
                                                       have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left (And.right (price t)))
                                                       have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                       have q31 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
                                                       have q32 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31) (Cash.L.packD _ _ q28)
                                                       have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                       have q35 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q8
                                                       have q36 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) (Cash.L.negD _ _ _ q23 q32)
                                                       have q38 := fun (q5 : Cash.L.D q11 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q12 q14 (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10
                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) 1 _ _ _ (Cash.L.packD _ _ q17) q20 q36 q5 rfl
                                                       have q39 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q40 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q42 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q41 (Cash.L.refute _ _ q38))
                                                       let q44 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                       let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                       let q46 := Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       let q47 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                       let q48 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q47)) 1 Cash.Proof.eps
                                                       let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                                                       let q50 := Cash.Proof.node q46 (Cash.Proof.node q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                       have q51 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q47) rfl
                                                       have q52 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                       have q53 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨2, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                       have q54 := Cash.L.assemble _ _ _ _ _ _ q52 q12 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q53 (@Cash.Proof.aj ℝ _ _ _)
                                                       have q55 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 (log q3))
                                                       have q56 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10, 0, 0⟩ q47)
                                                       have q57 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q45
                                                       have q58 := @Cash.Proof.aj ℝ q6 q46 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have q59 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q60 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                       have q63 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.azr ℝ q6 q62)
                                                       have q64 := Cash.Proof.both _ _ _ _ _ _ _ q61 q63 (@Cash.Proof.azl ℝ q6 q62)
                                                       have q65 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q54 q55 q56 q51 (Cash.Proof.left0 _ _ _ _ _ q57 q58) q64
                                                       have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                                                       have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q15 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp
                                                         (-g)))
                                                       have q68 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) q66 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q67))
                                                       have q69 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q70 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q72 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q73 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q74 := @Cash.Proof.both ℝ _ q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q62 (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q73 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q75 := Cash.Proof.both _ _ _ _ _ _ _ q71 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q77 := fun (q43 : Cash.L.D q50 3) => Cash.L.orClash _ _ _ _ q65 q68 (Cash.L.negD _ _ _ q75 q43)
                                                       have q78 := @Cash.L.unpackD ℝ q6 q50 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
                                                       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
                                                       have q80 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q80 rfl
                                                       have q82 := Cash.Proof.mulL _ _ _ _ _ _ q79 q81 (@Cash.Proof.aj ℝ _ _ _)
                                                       have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q48) (@Eq.refl Bool true)
                                                       have q84 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                       have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q84 rfl
                                                       have q86 := @Cash.Proof.aj ℝ q6 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       let q87 := Cash.Proof.node q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have q88 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                         ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q87
                                                       have q89 := Cash.Proof.mulL _ _ _ _ _ _ q82 (Cash.Proof.mulL _ _ _ _ _ _ q83 q85 q86) q88
                                                       let q91 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ q47)) 1 Cash.Proof.eps
                                                       let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q91
                                                       let q93 := Cash.Proof.node q45 (Cash.Proof.node q92 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                       have q94 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q47) rfl
                                                       have q95 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q52 q55 (@Cash.L.linkAtom ℝ _ _ _) q94 q57 (@Cash.Proof.both ℝ _ _ _ q45 _ _ _ _ q59 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q60
                                                         (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                                       have q96 := @Cash.Proof.cLeaf ℝ q6 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q97 := Cash.Proof.both _ _ _ _ _ _ _ q96 q70 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q98 := Cash.Proof.both _ _ _ _ _ _ _ q69 q97 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                                                       have q100 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q99 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q67))
                                                       have q102 := fun (q90 : Cash.L.D q93 3) => Cash.L.orClash _ _ _ _ q95 q100 (Cash.L.negD _ _ _ q98 q90)
                                                       have q103 := @Cash.L.unpackD ℝ q6 q93 Cash.Proof.Kind.eq (Cash.L.refute _ _ q102)
                                                       have q104 := @Cash.Proof.right1 ℝ _ q92 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q92 q60 (@Cash.Proof.azr ℝ q6 q92)
                                                       have q105 := Cash.Proof.both _ _ _ _ _ _ _ q59 q104 (@Cash.Proof.azl ℝ q6 q92)
                                                       have q106 := Cash.Proof.left0 _ _ _ _ _ q105 (@Cash.Proof.aj ℝ q6 q92 q87)
                                                       have q107 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q78 q89) q103 q106
                                                       let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                                       let q110 := Cash.Proof.pre q3 1 q7
                                                       let q111 := Cash.Proof.leaf ⟨5, 0, 0⟩ q110
                                                       let q112 := Cash.Proof.pre (Cash.L.Lg q111) 1 Cash.Proof.eps
                                                       let q113 := Cash.Proof.node q109 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q10)
                                                       have q114 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
                                                       have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q114 rfl
                                                       have q116 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ q47)
                                                       have q117 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                                                       have q119 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.azr ℝ q6 q118)
                                                       have q120 := Cash.Proof.both _ _ _ _ _ _ _ q96 q119 (@Cash.Proof.azl ℝ q6 q118)
                                                       have q121 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q116 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q111) q115
                                                         (@Cash.Proof.ajs ℝ q6 q10 q109) q120
                                                       have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q110) (@Eq.refl Bool true)
                                                       let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
                                                       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                                       have q127 := fun (q123 : Cash.L.D q124 6) => Cash.L.Product.conflict _ _ _ q125 1 1 _ (Cash.L.packD _ _ q17) (Cash.L.packD _ _ q67) q123 (@Eq.refl Bool true)
                                                       have q128 := @Cash.L.weaken ℝ _ q124 1 3 rfl (Cash.L.refute _ _ q127)
                                                       have q129 := @Cash.L.posScaleD ℝ _ q124 q111 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q122 q128
                                                       have q130 := @Cash.Proof.cLeaf ℝ q6 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q131 := @Cash.Proof.cLeaf ℝ q6 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q132 := Cash.Proof.both _ _ _ _ _ _ _ q131 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q133 := Cash.Proof.both _ _ _ _ _ _ _ q130 q132 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q135 := fun (q108 : Cash.L.D q113 3) => Cash.L.orClash _ _ _ _ q121 q129 (Cash.L.negD _ _ _ q133 q108)
                                                       have q136 := @Cash.L.unpackD ℝ q6 q113 Cash.Proof.Kind.eq (Cash.L.refute _ _ q135)
                                                       let q138 := Cash.Proof.node q118 q49
                                                       have q139 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.azr ℝ q6 q118)
                                                       have q140 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q122 (@Cash.L.topD ℝ q6 q124)
                                                       have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (p t)) (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ _ 5) (@Cash.Proof.normAtom ℝ q6 q3) q94) q115
                                                       have q142 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                       have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normNat ℝ _ 10) (@Cash.Proof.normAtom ℝ q6 q3) q51) q142
                                                       have q144 := @Cash.Proof.aj ℝ q6 q111 (Cash.Proof.leaf ⟨0, 10, 0⟩ q47)
                                                       have q146 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q110) rfl
                                                       have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 4⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                                                       have q148 := @Cash.Proof.aj ℝ q6 q124 (Cash.Proof.leaf ⟨0, 2, 0⟩ q47)
                                                       have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) rfl
                                                       have q152 := @Cash.Proof.cLeaf ℝ q6 q47 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                       have q153 := @Cash.Proof.left1 ℝ _ q111 (Cash.Proof.leaf ⟨0, 10, 0⟩ q47) (Cash.Proof.leaf ⟨10, 0, 0⟩ q47) Cash.Proof.z q111 q152 (@Cash.Proof.azr ℝ q6 q111)
                                                       have q154 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) q66 (Cash.L.packD _ _ q67)
                                                       have q159 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q160 := @Cash.Proof.right0 ℝ _ q49 q10 q62 Cash.Proof.z q10 q159 (@Cash.Proof.azl ℝ q6 q10)
                                                       have q161 := @Cash.Proof.aj ℝ q6 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                       have q162 := Cash.Proof.both _ _ _ _ _ _ _ q96 (Cash.Proof.left0 _ _ _ _ _ q160 q161) (@Cash.Proof.azl ℝ q6 q11)
                                                       have q165 := fun (q1 : ¬p t * (5 * q3) ≤ 10 * q3) => have q145 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q141 q143 q144)
                                                         (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q149 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q148)
                                                         (Cash.L.packD _ _ q145) :); have q151 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q150 q144) q149 :); have q156 := (fun
                                                         (q137 : Cash.L.D q138 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q111) q56 q153 q139 _ _ _ _ q140 q154 q151 q137 (@Eq.refl Bool true) :);
                                                         have q157 := (@Cash.L.unpackD ℝ q6 q138 Cash.Proof.Kind.gt (Cash.L.refute _ _ q156) :); have q158 := (Cash.Proof.hadd _ _ _ _ _ q136 q157 (@Cash.Proof.left1 ℝ _ q109 _ q138 _ _
                                                         (@Cash.Proof.both ℝ _ _ q10 q118 q49 _ _ _ q131 (@Cash.Proof.ajs ℝ _ q10 q49) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q109 _)) :);
                                                         have q163 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q107 q158 q162 :); have q164 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q163
                                                         (@Cash.Proof.both ℝ _ _ _ q10 _ _ _ _ q117 q73 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q164 :)
                                                       exact Classical.byContradiction q165)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @to_charZero _ _ qi4
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 208)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := fun (q1 : ¬t.a * Batch.h x - p t * (Batch.e x / Nat.cast (finrank ℚ K)) ≤ t.a * Band.target t.b K + 210 * rexp (-g)) => have q5 : ((p t) : ℝ) ≤ (2 * Band.ell t.b) := ((And.left (And.right (And.right (price t)))) :);
     have q6 : ((t.a * Band.target t.b K + 210 * rexp (-g)) : ℝ) < (t.a * Batch.h x - p t * (Batch.e x / Nat.cast (finrank ℚ K))) := ((not_le.mp q1) :); have q7 : ((Band.ell t.b) : ℝ) ≤ (2 * p t) := ((And.right (And.right (And.right
     (price t)))) :); (lt_irrefl _ (by linear_combination (1 / 10) * (mul_nonneg (sub_nonneg.mpr q5) (sub_nonneg.mpr e₂)) + (3 / 10) * q6 + (1 / 5) * (mul_nonneg (sub_nonneg.mpr q7)
                                         (sub_nonneg.mpr e₂)) + (3 / 10) * h₂ + (3 / 10) * u : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

set_option maxHeartbeats 4000000 in
theorem low_deficit (t : Wing) (x : Batch P K) {v g : ℝ}
    (e : HR.vol K v - t.b.ell - 5 * dimℚ K * exp (-g) ≤ x.e)
    (p : 10 ≤ g) :
    t.low.deficit (v+g+1) x ≤ g + 2 := by
  simp only [deficit,fuel,Wing.e,low,Nat.cast_one,one_mul,mul_one,div_one]
  unfold HR.vol at e
  have c : 5 * exp (-g) ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   let q5 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
                                   let q6 := Cash.Proof.leaf ⟨5, 0, 0⟩ q5
                                   let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                   have q9 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q10 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q6 q9 (@Cash.Proof.azl ℝ q4 q6)
                                   have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                   have q12 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q12
                                   have q14 := @Cash.Proof.ajs ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 5) (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) q15
                                   have q18 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q9 q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q20 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q12 q20 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                   have q24 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q23 (@Cash.L.topD ℝ _ _)
                                   have q28 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                   have q29 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                   have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q31 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                   have q32 := Cash.L.log2Upper _ _ q29 (Cash.Proof.left1 _ _ _ _ _ q30 q31)
                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q34 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q34 rfl
                                   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                                   have q37 := Cash.L.posScaleD _ _ _ 1 q28 q36 (Cash.L.packD _ _ q32)
                                   have q38 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
                                   have q39 := @Cash.Proof.hpos ℝ q4 (⟨1211638927941532144613, 0, 2083324999999⟩) rfl
                                   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1211638927941532144613, 0, 2083324999999⟩) (⟨1211638927941532144613, 0, 2083324999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1211638927941532144613, 0, 2083324999999⟩) (⟨0, 69921017955308, 83332⟩) q34 rfl
                                   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
                                   let q43 := Cash.Proof.pre g 1 Cash.Proof.eps
                                   have q44 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q44
                                   let q46 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                   have q47 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-g)))) q47
                                   have q49 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                   have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q45 q48 q49) (And.right (Cash.L.Rules.exp (-g)))
                                   have q51 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q52 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                   have q56 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q54 q55) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q53 (Cash.L.packD _ _ q50))
                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                                   have q60 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q42) (Cash.Proof.heqMul _ _ _ q56 q59) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                   let q63 := Cash.Proof.node (Cash.Proof.node q54 q62) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   have q64 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                   have q65 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (-g))))
                                   have q66 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q54
                                   have q67 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q68 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q8 q54 _ q8 q51 (@Cash.Proof.azl ℝ _ q8)) q67 (@Cash.Proof.azr ℝ q4 q8)
                                   have q69 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q64 q65 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q15 q66 q68
                                   have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                   have q71 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q23 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q70))
                                   have q72 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q73 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q47 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q72 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q77 := fun (q61 : Cash.L.D q63 3) => Cash.L.orClash _ _ _ _ q69 q71 (Cash.L.negD _ _ _ q75 q61)
                                   have q78 := @Cash.L.unpackD ℝ q4 q63 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
                                   have q79 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q12 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q81 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q83 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q83
                                   have q85 := @Cash.Proof.ajs ℝ q4 q55 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                   have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q84 q85
                                   have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 p
                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                   have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q43)
                                   have q91 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90) (Cash.L.negD _ _ 5 q82 (Cash.L.packD _ _ q87))
                                   have q92 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q43)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q80 q91)
                                   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                   have q95 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q55
                                   have q96 := Cash.Proof.hmul _ _ _ _ _ q92 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95)
                                   have q97 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q78 q96 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q54 q62 _ q55 _ _ _ (@Cash.Proof.ajs ℝ _ q54 _) (@Cash.Proof.aj ℝ _ q62 q55)
                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                   have q98 := @Cash.Proof.right1 ℝ _ q62 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) Cash.Proof.z q62 q52 (@Cash.Proof.azr ℝ q4 q62)
                                   have q99 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1211638927941532144613, 0, 2083324999999⟩) (⟨0, 10, 0⟩) (⟨1211638907108282144613, 0, 2083324999999⟩) rfl
                                   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q99 q51 (@Cash.Proof.azr ℝ _ _)
                                   have q101 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1211638907108282144613, 0, 2083324999999⟩ Cash.Proof.eps) q62
                                   have q102 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 69921017955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   have q103 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1211638907108282144613, 0, 2083324999999⟩ Cash.Proof.eps) q62) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 69921017955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                   have q104 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q100 q98 q101) q102 q103
                                   have q105 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q97 q104
                                   have q106 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                   have q107 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                   have q108 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   have q109 := Cash.L.log2Lower _ _ q29 (Cash.Proof.left0 _ _ _ _ _ q107 q108)
                                   have q110 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q111 := Cash.Proof.both _ _ _ _ _ _ _ q107 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q112 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q34 rfl
                                   have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj ℝ _ _ _)
                                   have q115 := Cash.L.posScaleD _ _ _ 2 q106 q114 (Cash.L.negD _ _ 1 q111 (Cash.L.packD _ _ q109))
                                   have q116 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q12 q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q118 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q117 q115)
                                   have q119 := @Cash.Proof.hpos ℝ q4 (⟨1211638907108282144613, 0, 2083324999999⟩) rfl
                                   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1211638907108282144613, 0, 2083324999999⟩) (⟨0, 1211638907108282144613, 2083324999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                   have q121 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1211638907108282144613, 0, 2083324999999⟩) (⟨69921017761814, 0, 83332⟩) q34 rfl
                                   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                   have q123 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q123 rfl
                                   have q125 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                   have q126 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q125 rfl
                                   have q127 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                   have q128 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   have q129 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q64 q29 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q124 q126 (Cash.Proof.left0 _ _ _ _ _ q127 q128) (@Eq.refl Bool true)
                                   have q130 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
                                   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q127 q130 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q132 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                   have q133 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q132 rfl
                                   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q34 rfl
                                   have q135 := Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ _ _ _)
                                   have q136 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl) q135 (Cash.L.negD _ _ 1 q131 (Cash.L.packD _ _ q129))
                                   have q137 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
                                   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q72 q137 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                   have q139 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨193494, 0, 83332⟩
                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q138 q136)
                                   have q140 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨69921017761814, 0, 83332⟩) (⟨193494, 0, 83332⟩)
                                     (⟨69921017955308, 0, 83332⟩) rfl
                                   have q141 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨69921017955308, 0, 83332⟩
                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                   have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1211638907108282144613, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨69921017955308, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                   have q143 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q140 q141) q142
                                   have q144 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q118 q119 q122) q139 q143
                                   have q145 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q105 q144 (@Cash.Proof.both ℝ _ _ _ _ _ q62 _ q62 (@Cash.Proof.left0 ℝ _ _ q62 _ _ q62 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q62)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q72 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                     (@Cash.Proof.azr ℝ q4 q62))
                                   have q146 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q148 := fun (q1 : ¬5 * rexp (-g) ≤ 1) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q13 q14) (Cash.Proof.negLE _ _ _ q1) :);
                                     have q22 := (Cash.L.negD _ _ 2 q21 (Cash.L.negD _ _ 1 q19 (Cash.L.packD _ _ q17)) :); have q26 := (fun (q3 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q10 (@Cash.Proof.azr ℝ q4 q8) _ 1 1 _ q24 q11 q22 q3 (@Eq.refl Bool true) :);
                                     have q27 := (@Cash.L.unpackD ℝ q4 q8 Cash.Proof.Kind.gt (Cash.L.refute _ _ q26) :); have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q145 q146 :); (Cash.Proof.hfalse q147 :)
                                   exact Classical.byContradiction q148)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := rdLog K
   let q3 := Band.ell t.b
   have q4 := @to_charZero _ _ qi4
   let q5 : ℝ := Nat.cast (finrank ℚ K)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q9 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
   let q10 := Cash.Proof.pre q5 1 q9
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨0, 1, 4⟩ q12
   let q14 := Cash.Proof.node q11 q13
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
   have q16 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q9)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) q16 rfl
   have q18 := Cash.Proof.mulR _ _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ _ _ _)
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q21 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.left0 _ _ _ _ _ q21 (@Cash.Proof.azl ℝ q8 q20)
   have q23 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
   have q24 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q24
   have q26 := @Cash.Proof.ajs ℝ q8 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q25 q26
   have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (@deg_one _ _ qi4)
   have q29 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q21 q29 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q31 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q24 q31 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q33 := Cash.L.negD _ _ 6 q32 (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q28))
   have q35 := fun (q19 : Cash.L.D q20 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q5 q20 _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q22
     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q19 q23 q33 (@Cash.L.topD ℝ _ _) rfl
   have q36 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 5) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ q9 q9 _ _ _ (@Cash.Proof.epsL ℝ q8 q9) rfl)) q36
   have q38 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ q9)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q37 q38
   have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 c
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
   have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ _ _ q20)
   have q44 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q49 := fun (q7 : Cash.L.D q14 1) => have q47 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨5, 0, 0⟩) rfl) q43 (Cash.L.negD _ _ _ q46 q7) :);
     (Cash.L.Product.conflict _ _ _ q18 _ 5 _ (Cash.L.refute _ _ q35) (Cash.L.packD _ _ q40) q47 rfl :)
   have q50 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 4⟩ q12)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q46 (Cash.L.refute _ _ q49))
   let q51 := q5⁻¹
   let q52 := Cash.Proof.pre q51 1 Cash.Proof.eps
   let q53 := Cash.Proof.pre q5 1 q52
   let q54 := Cash.Proof.pre q3 1 q53
   have q55 := @Cash.Proof.cLeaf ℝ q8 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q56 := Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps
   let q57 := Cash.Proof.pre q51 1 q56
   let q58 := Cash.Proof.pre q5 1 q57
   have q59 := @Cash.Proof.cLeaf ℝ q8 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q55 q59 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q61 := Cash.Proof.pre v 1 q12
   have q62 := @Cash.Proof.cLeaf ℝ q8 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q63 := Cash.Proof.pre q2 1 q12
   have q64 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q64 q29 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q66 := Cash.Proof.both _ _ _ _ _ _ _ q62 q65 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q67 := Cash.Proof.both _ _ _ _ _ _ _ q60 q66 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q71 := Cash.Proof.node q69 q70
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   let q73 := Cash.Proof.leaf ⟨1, 0, 1⟩ q63
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q12) rfl
   have q75 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q12)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q75 rfl
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q76 (@Cash.Proof.ajs ℝ q8 q20 q73)
   have q78 := Cash.Proof.preL v _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q12)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q77 q79 (@Cash.Proof.ajs ℝ _ _ q72)
   have q81 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q52)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q81) rfl
   have q83 := @Cash.Proof.preR ℝ _ q5 q57 Cash.Proof.eps q57 1 (@Cash.Proof.epsR ℝ q8 q57)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
   let q85 := Cash.Proof.pre q3 1 q52
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q88 := @Cash.Proof.mulL ℝ _ q86 q87 q20 q69 q70 q71 q82 q84 (@Cash.Proof.aj ℝ q8 q69 q70)
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q80 q88 (@Cash.Proof.ajs ℝ _ _ q71)
   have q90 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q91 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q92 := @Cash.Proof.cLeaf ℝ q8 q91 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q21 q92 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q93 q90 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q95 := @Cash.Proof.cLeaf ℝ q8 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q99 := @Cash.Proof.both ℝ _ q97 q98 q86 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q95 q96 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q94 q99 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q102 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q101
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q91) rfl
   have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q102 q103
   have q105 := @Cash.Proof.cLeaf ℝ q8 q91 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q106 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q2 2) q104) q105
   have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ v g _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normOne ℝ q8)
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q106 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q108 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q52)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
   let q110 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q113 := @Cash.Proof.normMul ℝ _ q3 q51 q111 q112 q86 (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q51) q109
   have q114 := @Cash.Proof.cLeaf ℝ q8 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.normNeg ℝ _ (q3 / q5) q86 q97 (Eq.trans (@Cash.Rules.div_rule ℝ q8 q3 q5) q113) q114
   have q116 := Cash.Proof.normSub _ _ _ _ _ q107 q115 (@Cash.Proof.left1 ℝ _ _ _ q97 _ _ (@Cash.Proof.ajs ℝ _ _ q97) (@Cash.Proof.aj ℝ _ _ _))
   have q117 := Cash.Proof.preR q51 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q56)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q120 := @Cash.Proof.normMul ℝ _ (Batch.e x) q51 q119 q112 q87 (@Cash.Proof.normAtom ℝ q8 (Batch.e x)) (@Cash.Proof.normAtom ℝ q8 q51) q118
   have q121 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Batch.e x) q5) q120
   have q122 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @Cash.Proof.normNeg ℝ _ (Batch.e x / q5) q87 q98 q121 q122
   have q124 := Cash.Proof.normSub _ _ _ _ _ q116 q123 (@Cash.Proof.left1 ℝ _ _ _ q98 _ _ (@Cash.Proof.left0 ℝ _ q97 _ q98 _ _ (@Cash.Proof.aj ℝ _ q97 q98) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q125 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q91)
   let q127 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q91)
   have q128 := @Cash.Proof.aj ℝ q8 q127 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))
   have q129 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q125 q126) q128
   have q130 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q131 := Cash.Proof.node q97 q98
   have q132 := Cash.Proof.left1 _ _ _ _ _ q130 (@Cash.Proof.azr ℝ q8 q131)
   have q133 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q127 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))) q131
   have q134 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q134 q130 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q136 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.ajs ℝ _ _ _)) q135
   have q137 := Cash.Proof.normSub _ _ _ _ _ q124 q136 (Cash.Proof.both _ _ _ _ _ _ _ q129 q132 q133)
   let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q144 := Cash.Proof.leaf ⟨0, 1, 1⟩ q63
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q61) rfl
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 4⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q8 q63) rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
   have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ q13)
   let q150 := Cash.Proof.leaf ⟨1, 0, 4⟩ q61
   let q151 := Cash.Proof.leaf ⟨0, 1, 9⟩ q63
   let q152 := Cash.Proof.node q151 q13
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ q146 q149 (@Cash.Proof.aj ℝ q8 q150 q152)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q54) rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q58) rfl
   have q156 := Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@Cash.Proof.aj ℝ _ _ _)
   let q157 := Cash.Proof.leaf ⟨0, 1, 4⟩ q54
   let q158 := Cash.Proof.leaf ⟨0, 1, 4⟩ q58
   have q159 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q157 q158) (Cash.Proof.node q150 q152)
   let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   let q163 := Cash.Proof.node q69 q162
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
   have q165 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q53)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   have q167 := Cash.Proof.mulR _ _ _ _ _ _ q164 q166 (@Cash.Proof.ajs ℝ q8 q111 q141)
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q170 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
   have q174 := fun (q171 : q5 = 0) => have q172 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q5 q20 _ (@Cash.Proof.normAtom ℝ q8 q5) q29)
     (@Cash.Proof.azl ℝ _ _)) q171 :); have q173 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q172) (@Cash.L.negD ℝ _ q20 _ 3 q29 (@Cash.L.weaken ℝ _ q20 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q35))) :); (Cash.L.botD _ q173 :)
   have q176 := @Cash.Proof.cLeaf ℝ q8 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q52)
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
   have q179 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q51) q178
   have q180 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q169
   have q181 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q179 q176) q180
   have q185 := fun (q168 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q169) 3) => have q184 := (fun (q175 : q5 * q51 = 1) => have q182 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q181 q175 :);
     have q183 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q182) q168 :); (Cash.L.botD _ q183 :) :); (Or.elim (And.right (And.right q170)) q174 q184 :)
   have q187 := fun (q161 : Cash.L.D q163 3) => Cash.L.Product.conflict _ _ _ q167 _ _ 3 (@Cash.L.topD ℝ q8 q111) (Cash.L.refute _ _ q185) (@Cash.L.negD ℝ _ q163 _ 3 (@Cash.Proof.both ℝ _ q69 q162 q141 q111 _ _ _ q55
     (@Cash.Proof.cLeaf ℝ _ q110 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q161) rfl
   have q188 := @Cash.L.unpackD ℝ q8 q163 Cash.Proof.Kind.eq (Cash.L.refute _ _ q187)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q54) rfl
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
   have q191 := Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ _ _ _)
   have q192 := @Cash.Proof.cLeaf ℝ q8 q54 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   let q193 := Cash.Proof.leaf ⟨1, 0, 4⟩ q54
   have q194 := @Cash.Proof.left0 ℝ _ q157 q158 q193 Cash.Proof.z q158 q192 (@Cash.Proof.azl ℝ q8 q158)
   let q195 := Cash.Proof.leaf ⟨0, 1, 4⟩ q110
   let q196 := Cash.Proof.node q195 q13
   have q197 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q13 q195) (@Cash.Proof.aj ℝ q8 q151 q196)
   let q198 := Cash.Proof.node q151 q196
   have q199 := Cash.Proof.left1 _ _ _ _ _ q197 (@Cash.Proof.aj ℝ q8 q150 q198)
   let q200 := Cash.Proof.node q150 q198
   have q201 := Cash.Proof.both _ _ _ _ _ _ _ q194 q199 (@Cash.Proof.aj ℝ q8 q158 q200)
   let q204 := Cash.Proof.pre q5 1 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
   let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   let q206 := Cash.Proof.leaf ⟨0, 5, 0⟩ q10
   let q207 := Cash.Proof.pre q5 2 q52
   let q208 := Cash.Proof.pre q2 1 q207
   let q209 := Cash.Proof.leaf ⟨1, 0, 1⟩ q208
   let q210 := Cash.Proof.node q206 q209
   let q211 := Cash.Proof.node q205 q210
   let q212 := Cash.Proof.node q69 q211
   let q213 := Cash.Proof.pre v 1 q207
   let q214 := Cash.Proof.leaf ⟨0, 1, 0⟩ q213
   let q215 := Cash.Proof.node q212 q214
   let q216 := Cash.Proof.pre q5 2 (Cash.Proof.pre q51 1 q9)
   let q217 := Cash.Proof.leaf ⟨5, 0, 0⟩ q216
   let q218 := Cash.Proof.pre q5 2 (Cash.Proof.pre q51 1 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
   let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q218
   let q220 := Cash.Proof.node q217 (Cash.Proof.node q143 q219)
   let q221 := Cash.Proof.node q144 q162
   let q222 := Cash.Proof.node q220 q221
   let q223 := Cash.Proof.node q215 q222
   have q224 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
   have q225 := Cash.Proof.preB q5 _ _ _ 1 1 (Cash.Proof.preR q51 _ _ _ 1 q224)
   have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q225 (@Eq.refl Bool true)
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q9 q52 _ 1 1 (@Cash.Proof.preR ℝ _ q51 q9 _ q9 1 (@Cash.Proof.epsR ℝ _ q9))) rfl
   have q228 := Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@Cash.Proof.ajs ℝ q8 q219 q217)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q204) (@Eq.refl Bool true)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
   let q231 := Cash.Proof.node q205 q206
   have q232 := @Cash.Proof.mulL ℝ _ q205 q206 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q205 q206 q231 q229 q230 (@Cash.Proof.aj ℝ q8 q205 q206)
   let q233 := Cash.Proof.node q217 q219
   have q234 := Cash.Proof.mulR _ _ _ _ _ _ q232 q228 (@Cash.Proof.aj ℝ q8 q231 q233)
   have q235 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 q52)
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL v _ _ _ 1 q235) rfl
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL q2 _ _ _ 1 q235) rfl
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   let q239 := Cash.Proof.node q69 q209
   have q240 := @Cash.Proof.mulL ℝ _ q144 q162 q169 q209 q69 q239 q237 q238 (@Cash.Proof.ajs ℝ q8 q209 q69)
   have q241 := Cash.Proof.mulL _ _ _ _ _ _ q236 q240 (@Cash.Proof.ajs ℝ q8 q214 q239)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q61) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q63) rfl
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
   have q245 := Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@Cash.Proof.aj ℝ q8 q144 q162)
   let q246 := Cash.Proof.node q143 q221
   have q247 := @Cash.Proof.mulL ℝ _ q143 q221 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q143 q221 q246 q242 q245 (@Cash.Proof.aj ℝ q8 q143 q221)
   let q248 := Cash.Proof.node q239 q214
   have q249 := Cash.Proof.mulR _ _ _ _ _ _ q247 q241 (@Cash.Proof.ajs ℝ q8 q246 q248)
   have q250 := @Cash.Proof.left1 ℝ _ q205 q206 q209 q210 q211 (@Cash.Proof.aj ℝ q8 q206 q209) (@Cash.Proof.aj ℝ q8 q205 q210)
   have q251 := @Cash.Proof.right1 ℝ _ q69 q209 q231 q211 q212 q250 (@Cash.Proof.aj ℝ q8 q69 q211)
   have q252 := @Cash.Proof.right0 ℝ _ q239 q214 q231 q212 q215 q251 (@Cash.Proof.aj ℝ q8 q212 q214)
   have q253 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q219 q143) (@Cash.Proof.aj ℝ _ q217 _)
   have q254 := Cash.Proof.right0 _ _ _ _ _ q253 (@Cash.Proof.aj ℝ q8 q220 q221)
   have q255 := @Cash.Proof.both ℝ _ q231 q233 q248 q246 q215 q222 q223 q252 q254 (@Cash.Proof.aj ℝ q8 q215 q222)
   have q257 := fun (q203 : Cash.L.D q223 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q234 q249 q255) _ _ _ (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q185) q203 rfl
   have q258 := @Cash.L.unpackD ℝ q8 q223 Cash.Proof.Kind.eq (Cash.L.refute _ _ q257)
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q54) rfl
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q204) rfl
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) rfl
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 4⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q8 q208) (@Eq.refl Bool true)
   let q263 := Cash.Proof.leaf ⟨0, 1, 9⟩ q208
   have q264 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.aj ℝ q8 q11 q263)
   let q265 := Cash.Proof.leaf ⟨0, 1, 4⟩ q204
   let q266 := Cash.Proof.node q11 q263
   have q267 := Cash.Proof.mulL _ _ _ _ _ _ q260 q264 (@Cash.Proof.aj ℝ q8 q265 q266)
   have q268 := Cash.Proof.mulL _ _ _ _ _ _ q259 q267 (@Cash.Proof.aj ℝ _ q157 _)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q213) (@Eq.refl Bool true)
   let q270 := Cash.Proof.node q157 (Cash.Proof.node q265 q266)
   let q271 := Cash.Proof.leaf ⟨1, 0, 4⟩ q213
   have q272 := Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@Cash.Proof.aj ℝ q8 q270 q271)
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q216) (@Eq.refl Bool true)
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q61) rfl
   have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q218) (@Eq.refl Bool true)
   let q276 := Cash.Proof.leaf ⟨0, 1, 4⟩ q61
   let q277 := Cash.Proof.leaf ⟨1, 0, 4⟩ q218
   have q278 := Cash.Proof.mulL _ _ _ _ _ _ q274 q275 (@Cash.Proof.aj ℝ q8 q276 q277)
   let q279 := Cash.Proof.leaf ⟨0, 1, 0⟩ q216
   let q280 := Cash.Proof.node q276 q277
   have q281 := Cash.Proof.mulL _ _ _ _ _ _ q273 q278 (@Cash.Proof.aj ℝ q8 q279 q280)
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 4⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q8 q63) rfl
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q110) rfl
   have q284 := Cash.Proof.mulL _ _ _ _ _ _ q282 q283 (@Cash.Proof.aj ℝ _ _ _)
   let q285 := Cash.Proof.node q279 q280
   let q286 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ q63) (Cash.Proof.leaf ⟨1, 0, 4⟩ q110)
   have q287 := Cash.Proof.mulL _ _ _ _ _ _ q281 q284 (@Cash.Proof.aj ℝ q8 q285 q286)
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q272 q287 (@Cash.Proof.aj ℝ _ _ _)
   have q290 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q290) rfl
   have q292 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q293 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
   have q294 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 HR.gaussianVol) q292 q293
   have q295 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q294 (And.left gaussian)
   have q297 := fun (q289 : Cash.L.D q205 2) => Cash.L.Product.conflict _ _ _ q291 _ 5 _ (Cash.L.refute _ _ q35) (Cash.L.packD _ _ q295) q289 (@Eq.refl Bool true)
   have q298 := @Cash.L.unpackD ℝ q8 q205 Cash.Proof.Kind.ge (Cash.L.refute _ _ q297)
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q204) rfl
   let q300 := Cash.Proof.leaf ⟨1, 0, 4⟩ q204
   have q301 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q205 (Cash.Proof.leaf ⟨1, 0, 4⟩ Cash.Proof.eps) q300 q298 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 4⟩) rfl) q299
   let q303 := Cash.Proof.node q70 q209
   let q304 := Cash.Proof.node q69 q303
   let q305 := Cash.Proof.node q304 q214
   let q306 := Cash.Proof.node q305 q233
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.preB ℝ _ q5 q9 q52 _ 1 1 (@Cash.Proof.preR ℝ _ q51 q9 _ q9 1 (@Cash.Proof.epsR ℝ _ q9))) rfl
   let q309 := Cash.Proof.leaf ⟨1, 0, 0⟩ q218
   let q310 := Cash.Proof.leaf ⟨0, 5, 0⟩ q216
   have q311 := Cash.Proof.mulL _ _ _ _ _ _ q307 q308 (@Cash.Proof.ajs ℝ q8 q309 q310)
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL v _ _ _ 1 q235) rfl
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL q2 _ _ _ 1 q235) rfl
   have q315 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q117) rfl
   let q316 := Cash.Proof.leaf ⟨0, 1, 1⟩ q208
   have q317 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.ajs ℝ q8 q316 q142)
   let q318 := Cash.Proof.node q142 q316
   have q319 := Cash.Proof.mulL _ _ _ _ _ _ q317 q313 (@Cash.Proof.ajs ℝ q8 q318 q141)
   let q320 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
   let q321 := Cash.Proof.node q141 q318
   have q322 := Cash.Proof.mulL _ _ _ _ _ _ q312 q319 (@Cash.Proof.ajs ℝ q8 q320 q321)
   have q323 := Cash.Proof.mulL _ _ _ _ _ _ q311 q322 (@Cash.Proof.ajs ℝ _ _ _)
   have q324 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q325 := Cash.Proof.both _ _ _ _ _ _ _ q64 q324 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q326 := @Cash.Proof.cLeaf ℝ q8 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q327 := Cash.Proof.node q73 q119
   have q328 := @Cash.Proof.both ℝ _ q327 q111 (Cash.Proof.node q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)) q162 Cash.Proof.z Cash.Proof.z Cash.Proof.z q325 q326 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q329 := Cash.Proof.both _ _ _ _ _ _ _ q62 q328 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q330 := @Cash.Proof.cLeaf ℝ q8 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q331 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   let q332 := Cash.Proof.leaf ⟨0, 1, 0⟩ q204
   let q333 := Cash.Proof.leaf ⟨5, 0, 0⟩ q10
   have q334 := @Cash.Proof.both ℝ _ q332 q333 q205 q206 Cash.Proof.z Cash.Proof.z Cash.Proof.z q330 q331 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q335 := Cash.Proof.both _ _ _ _ _ _ _ q334 q329 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q336 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q2 _) (@Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) q101) q103)) q105
   have q337 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normAtom ℝ q8 HR.gaussianVol) (@Cash.Proof.aj ℝ _ _ _)) q336 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q338 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q12)
   have q339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q338 rfl
   have q340 := Cash.Proof.preR v _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q12)
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 rfl
   have q342 := Cash.Proof.mulR _ _ _ _ _ _ q339 q341 (@Cash.Proof.ajs ℝ q8 q144 q143)
   have q343 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q143 q144) q205
   have q344 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q337 (Cash.Proof.mulR _ _ _ _ _ _ q342 q291 q343)
   have q345 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q326
   have q346 := Cash.Proof.normSub _ _ _ _ _ q344 q345 (@Cash.Proof.left1 ℝ _ q205 _ q162 q246 _ (@Cash.Proof.left1 ℝ _ q143 q144 q162 q221 q246 (@Cash.Proof.aj ℝ q8 q144 q162) (@Cash.Proof.aj ℝ q8 q143 q221))
     (@Cash.Proof.aj ℝ _ q205 q246))
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q16 rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q12) rfl
   have q349 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 5) (@Cash.Proof.normAtom ℝ q8 q5) q348
   have q350 := Cash.Proof.normMul _ _ _ _ _ q349 (@Cash.Proof.normAtom ℝ q8 (rexp (-g))) q347
   have q351 := Cash.Proof.normSub _ _ _ _ _ q346 (Cash.Proof.normNeg _ _ _ q350 q331) (@Cash.Proof.left0 ℝ _ q205 q246 q206 q231 _ (@Cash.Proof.aj ℝ q8 q205 q206) (@Cash.Proof.aj ℝ _ q231 q246))
   have q352 := @Cash.Proof.cLeaf ℝ q8 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q353 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q354 := @Cash.Proof.both ℝ _ q205 q206 q332 q333 Cash.Proof.z Cash.Proof.z Cash.Proof.z q352 q353 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q355 := @Cash.Proof.cLeaf ℝ q8 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q356 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q357 := @Cash.Proof.cLeaf ℝ q8 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q358 := Cash.Proof.both _ _ _ _ _ _ _ q356 q357 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q359 := @Cash.Proof.both ℝ _ q143 q221 q72 (Cash.Proof.node q73 q111) Cash.Proof.z Cash.Proof.z Cash.Proof.z q355 q358 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q360 := Cash.Proof.both _ _ _ _ _ _ _ q354 q359 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q361 := Cash.Proof.node q327 q111
   have q362 := @Cash.Proof.right0 ℝ _ q73 q111 q119 q327 q361 (@Cash.Proof.ajs ℝ q8 q119 q73) (@Cash.Proof.aj ℝ q8 q327 q111)
   have q363 := Cash.Proof.right1 _ _ _ _ _ q362 (@Cash.Proof.aj ℝ q8 q72 q361)
   have q364 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q332 q333) (Cash.Proof.node q72 q361)
   have q365 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Batch.e x)) (Cash.Proof.normNeg _ _ _ q351 q360) (Cash.Proof.right1 _ _ _ _ _ q363 q364)
   have q366 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q365 e
   have q370 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q371 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q51) q370 (@Cash.Proof.azr ℝ q8 q112)
   have q378 := fun (q375 : q5 ≤ 0) => have q376 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.normNeg ℝ _ q5 q20 _ (@Cash.Proof.normAtom ℝ q8 q5) q29)
     (@Cash.Proof.azl ℝ _ _)) q375 :); have q377 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q376) (@Cash.L.negD ℝ _ q20 _ 1 q29 (Cash.L.refute _ _ q35)) :); (Cash.L.botD _ q377 :)
   have q379 := fun (q368 : Cash.L.D q112 6) => have q374 := (fun (q369 : 0 < q51) => have q372 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q371 q369 :); have q373 := (Cash.L.intersect _ 1 _
     (@Cash.L.packD ℝ _ q112 Cash.Proof.Kind.gt q372) q368 :); (Cash.L.botD _ q373 :) :); (Or.elim (And.left q170) q374 q378 :)
   have q381 := fun (q367 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) 6) => Cash.L.Product.conflict _ _ _ q178 _ _ _ (Cash.L.refute _ _ q35) (Cash.L.refute _ _ q379) q367 rfl
   have q382 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q383 := @Cash.Proof.both ℝ _ q70 q209 q142 q316 Cash.Proof.z Cash.Proof.z Cash.Proof.z q59 q382 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q384 := @Cash.Proof.both ℝ _ q69 q303 q141 q318 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q383 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q385 := @Cash.Proof.cLeaf ℝ q8 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q386 := @Cash.Proof.both ℝ _ q304 q214 q321 q320 Cash.Proof.z Cash.Proof.z Cash.Proof.z q384 q385 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q387 := @Cash.Proof.cLeaf ℝ q8 q216 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q388 := @Cash.Proof.cLeaf ℝ q8 q218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q389 := @Cash.Proof.both ℝ _ q217 q219 q310 q309 Cash.Proof.z Cash.Proof.z Cash.Proof.z q387 q388 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q390 := @Cash.Proof.both ℝ _ q305 q233 (Cash.Proof.node q321 q320) (Cash.Proof.node q310 q309) Cash.Proof.z Cash.Proof.z Cash.Proof.z q386 q389 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q392 := fun (q302 : Cash.L.D q306 2) => Cash.L.Product.conflict _ _ _ q323 6 _ 1 (Cash.L.negD _ _ 5 q335 (Cash.L.packD _ _ q366)) (Cash.L.refute _ _ q381) (Cash.L.negD _ _ _ q390 q302) rfl
   have q393 := @Cash.L.unpackD ℝ q8 q306 Cash.Proof.Kind.ge (Cash.L.refute _ _ q392)
   have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q213) rfl
   have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ q8 q58) rfl
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 4⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q8 q208) rfl
   let q397 := Cash.Proof.leaf ⟨1, 0, 4⟩ q58
   let q398 := Cash.Proof.leaf ⟨1, 0, 9⟩ q208
   have q399 := Cash.Proof.mulL _ _ _ _ _ _ q395 q396 (@Cash.Proof.aj ℝ q8 q397 q398)
   let q400 := Cash.Proof.node q397 q398
   have q401 := Cash.Proof.mulL _ _ _ _ _ _ q189 q399 (@Cash.Proof.aj ℝ q8 q193 q400)
   let q402 := Cash.Proof.node q193 q400
   let q403 := Cash.Proof.leaf ⟨0, 1, 4⟩ q213
   have q404 := Cash.Proof.mulL _ _ _ _ _ _ q401 q394 (@Cash.Proof.aj ℝ q8 q402 q403)
   have q405 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q216) rfl
   have q406 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q218) rfl
   let q407 := Cash.Proof.leaf ⟨1, 0, 0⟩ q216
   let q408 := Cash.Proof.leaf ⟨0, 1, 4⟩ q218
   have q409 := Cash.Proof.mulL _ _ _ _ _ _ q405 q406 (@Cash.Proof.aj ℝ q8 q407 q408)
   let q410 := Cash.Proof.node q407 q408
   have q411 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q402 q403) q410
   have q412 := Cash.Proof.hmul _ _ _ _ _ q393 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q404 q409 q411)
   let q413 := Cash.Proof.node q300 q400
   have q414 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q300 q400) (@Cash.Proof.aj ℝ q8 q193 q413)
   let q415 := Cash.Proof.node q193 q413
   have q416 := Cash.Proof.right0 _ _ _ _ _ q414 (@Cash.Proof.aj ℝ q8 q415 q403)
   have q417 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q415 q403) q410
   have q418 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q301 q412 (Cash.Proof.right0 _ _ _ _ _ q416 q417)
   have q419 := @Cash.Proof.cLeaf ℝ q8 q204 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have q420 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q421 := @Cash.Proof.left1 ℝ _ q11 q263 q398 Cash.Proof.z q11 q420 (@Cash.Proof.azr ℝ q8 q11)
   let q422 := Cash.Proof.node q397 q11
   have q423 := @Cash.Proof.right1 ℝ _ q397 q398 q266 q11 q422 q421 (@Cash.Proof.aj ℝ q8 q397 q11)
   have q424 := Cash.Proof.both _ _ _ _ _ _ _ q419 q423 (@Cash.Proof.azl ℝ q8 q422)
   have q425 := Cash.Proof.both _ _ _ _ _ _ _ q192 q424 (@Cash.Proof.azl ℝ q8 q422)
   have q426 := @Cash.Proof.cLeaf ℝ q8 q213 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
   have q427 := @Cash.Proof.both ℝ _ q270 q271 q415 q403 q422 Cash.Proof.z q422 q425 q426 (@Cash.Proof.azr ℝ q8 q422)
   have q428 := @Cash.Proof.cLeaf ℝ q8 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q429 := @Cash.Proof.cLeaf ℝ q8 q218 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
   have q430 := @Cash.Proof.left1 ℝ _ q276 q277 q408 Cash.Proof.z q276 q429 (@Cash.Proof.azr ℝ q8 q276)
   have q431 := @Cash.Proof.both ℝ _ q279 q280 q407 q408 Cash.Proof.z q276 q276 q428 q430 (@Cash.Proof.azl ℝ q8 q276)
   let q432 := Cash.Proof.node q276 q286
   have q433 := @Cash.Proof.left0 ℝ _ q285 q286 q410 q276 q432 q431 (@Cash.Proof.aj ℝ q8 q276 q286)
   have q434 := Cash.Proof.both _ _ _ _ _ _ _ q427 q433 (@Cash.Proof.aj ℝ q8 q422 q432)
   have q435 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q258 q288) q418 q434
   have q436 := @Cash.Proof.cLeaf ℝ q8 q58 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have q437 := @Cash.Proof.right0 ℝ _ q397 q11 q158 Cash.Proof.z q11 q436 (@Cash.Proof.azl ℝ q8 q11)
   have q438 := @Cash.Proof.cLeaf ℝ q8 q61 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
   have q439 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q440 := @Cash.Proof.cLeaf ℝ q8 q110 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have q441 := @Cash.Proof.left0 ℝ _ q195 q13 (Cash.Proof.leaf ⟨1, 0, 4⟩ q110) Cash.Proof.z q13 q440 (@Cash.Proof.azl ℝ q8 q13)
   have q442 := Cash.Proof.both _ _ _ _ _ _ _ q439 q441 (@Cash.Proof.azl ℝ q8 q13)
   have q443 := Cash.Proof.both _ _ _ _ _ _ _ q438 q442 (@Cash.Proof.azl ℝ q8 q13)
   have q444 := @Cash.Proof.both ℝ _ q158 q200 q422 q432 q11 q13 q14 q437 q443 (@Cash.Proof.aj ℝ q8 q11 q13)
   have q447 := fun (q1 : ¬v + g + 1 - q2 / 2 - q3 / q5 - Batch.e x / q5 ≤ g + 2) => have q138 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q137 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q140 := (fun (q68 : Cash.L.D (Cash.Proof.node q71
     (Cash.Proof.node q72 (Cash.Proof.node q73 q20))) 5) => Cash.L.Product.conflict _ _ _ q89 2 _ _ (Cash.L.negD _ _ 1 q100 (Cash.L.packD _ _ q138)) (Cash.L.refute _ _ q35) q68 rfl :); have q145 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node
     (Cash.Proof.node q141 q142) (Cash.Proof.node q143 (Cash.Proof.node q144 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q67 (Cash.L.refute _ _ q140)) :); have q160 := (Cash.Proof.hmul _ _ _ _ _ q145
     (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q156 q153 q159) :); have q202 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q160 (Cash.Proof.heqMul _ _ _ q188 q191) q201 :);
     have q445 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q202 q435 q444 :); have q446 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q50 q445 (@Cash.Proof.both ℝ _ _ _ q11 q13 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q446 :)
   exact Classical.byContradiction q447)

theorem seed (P : Setup F S) [Laws P] [Gaussian P]
    (ι : K →+* F) (g : ℝ) (hg : 10 ≤ g) :
    ∀ᶠ w in atTop, ∀ t : Wing, ∃ x : Batch P K,
      t.low.Fly ι w x ∧
      t.low.cost x ≤ t.a * t.b.target K + 210 * exp (-g) ∧
      t.low.deficit w x ≤ g + 2 := by
  have large : Tendsto (fun w => w - (g+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [large.eventually (single P ι g hg)] with w h t
  obtain ⟨x,s,e,d⟩ := h t.b t.ratio
  rw [show w = (w - (g+1)) + g + 1 by ring]
  refine ⟨x,?_,t.low_cost x e d,t.low_deficit x e hg⟩
  rwa [Fly, low_high]

end Wing

namespace Kite
variable (k : Kite)

/-- Seed cost in LP units. -/
def starting (K : Type) [Field K] [NumberField K] :=
  (k.base.p + 16*k.r) * (rdLog K/2) + 10 * k.base.p * log (3/k.base.p)

set_option maxHeartbeats 4000000 in
theorem starting_nonneg : 0 ≤ k.starting K := by
  unfold starting
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Wing.p k.base
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q7 := log (3 / q2)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q10 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q11 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q11 rfl
   have q13 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
   have q16 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q17 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q12 q14 (Cash.Proof.left0 _ _ _ _ _ q15 q16) (@Eq.refl Bool true)
   have q18 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q20 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 198119⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198119⟩) (⟨0, 3125, 4952⟩) q22 rfl
   have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
   have q25 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 198119⟩) rfl) q24 (Cash.L.negD _ _ 1 q19 (Cash.L.packD _ _ q17))
   have q26 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
   have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q29 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q28 q25)
   have q30 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q31 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q33 := Cash.L.log2Upper _ _ q9 (Cash.Proof.left1 _ _ _ _ _ q31 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := Cash.L.posScaleD _ _ _ 1 q30 q36 (Cash.L.packD _ _ q33)
   have q38 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
   have q39 := @Cash.Proof.hpos ℝ q8 (⟨2402265100367121, 0, 49999999⟩) rfl
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q20 rfl
   have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
   let q43 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   have q44 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
   have q48 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let q49 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q50 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q50
   have q52 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q51 q52
   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 (And.right (And.right (spread k)))
   have q55 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q58 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 (log q2))
   have q59 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q60 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
   have q62 := fun (q45 : Cash.L.D q46 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q58 (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q59 q60) (@Cash.Proof.azr ℝ q8 q46) 1 _ 6 _ (Cash.L.packD _ _ q47) q48
     (Cash.L.negD _ _ 5 q57 (Cash.L.packD _ _ q54)) q45 (@Eq.refl Bool true)
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q64 := @Cash.L.unpackD ℝ q8 q63 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q44 (Cash.L.refute _ _ q62))
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
   have q66 := Cash.Proof.hmul _ _ _ _ _ q64 (@Cash.Proof.hpos ℝ q8 (⟨3125, 0, 4952⟩) rfl) q65
   have q67 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q42) q66 (@Cash.Proof.aj ℝ _ _ _)
   have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q2)) q44
   let q69 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
   have q70 := @Cash.Proof.cLeaf ℝ q8 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q2⁻¹)) q70
   have q72 := @Cash.Proof.aj ℝ q8 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
   have q73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q68 q71 q72) (And.right (And.right (Cash.L.Rules.inv q2)))
   have q74 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf ℝ q8 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   have q78 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q46 q77) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q76 (Cash.L.packD _ _ q73))
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q69) rfl
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q83 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q84 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q85 := Cash.L.log2Lower _ _ q9 (Cash.Proof.left0 _ _ _ _ _ q83 q84)
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q83 q26 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
   have q90 := Cash.L.posScaleD _ _ _ 2 q82 q89 (Cash.L.negD _ _ 1 q86 (Cash.L.packD _ _ q85))
   have q91 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q55 q91 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q93 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q92 q90)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q20 rfl
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
   have q97 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q78 q81) (Cash.Proof.hmul _ _ _ _ _ q93 q39 q96) (@Cash.Proof.ajs ℝ _ _ _)
   let q99 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   let q102 := Cash.Proof.pre q2 1 q99
   let q104 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
   let q105 := Cash.Proof.pre k.r 1 q104
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
   let q107 := Cash.Proof.pre q2 1 q104
   let q108 := Cash.Proof.leaf ⟨1, 0, 15⟩ q107
   have q109 := Cash.Proof.preL k.r _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q104)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q104)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) q111 rfl
   let q113 := Cash.Proof.pre k.r 1 Cash.Proof.eps
   have q114 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q113) (Cash.Proof.leaf ⟨1, 0, 15⟩ q49) (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) q106 q108 (Cash.Proof.node q106 q108) q110 q112 (@Cash.Proof.aj ℝ q8 q106 q108)
   let q116 := Cash.Proof.leaf ⟨16, 0, 0⟩ q113
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q113) rfl
   have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q119 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q113)
   have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 k.r) q118 q119
   have q121 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (And.left (spread k))
   have q122 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨16, 0, 0⟩) rfl) q117 (Cash.L.packD _ _ q121)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 15⟩) (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q49) rfl
   have q124 := Cash.Proof.mulL _ _ _ _ _ _ q117 q123 (@Cash.Proof.aj ℝ _ q116 _)
   have q126 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q8 q116)
   let q127 := Cash.Proof.pre (Cash.L.Lg q116) 1 Cash.Proof.eps
   have q128 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q127)
   have q129 := @Cash.Proof.cLeaf ℝ q8 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q130 := @Cash.Proof.both ℝ _ q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q127) q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q129 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q131 := @Cash.L.topD ℝ q8 (Cash.Proof.node q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q127))
   have q133 := fun (q115 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q113) (Cash.Proof.leaf ⟨1, 0, 15⟩ q49)) 6) => have q125 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨16, 0, 0⟩) rfl) q124 q115 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q116) (Cash.L.linkNeg _ _ _ q58 q50) q126 (Cash.Proof.left0 _ _ _ _ _ q74 q128) _ 2 _ 7 q122 (Cash.L.negD _ _ 1 q50 (Cash.L.packD _ _ q47)) q125
        (Cash.L.negD _ _ _ q130 q131) (@Eq.refl Bool true) :)
   have q134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q118 (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
   have q136 := fun (q103 : Cash.L.D (Cash.Proof.node q106 q108) 2) => Cash.L.Product.conflict _ _ _ q114 _ 5 _ (Cash.L.refute _ _ q133) (Cash.L.packD _ _ q134) q103 rfl
   have q137 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) rfl
   have q139 := @Cash.Proof.both ℝ _ q106 q108 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) (Cash.Proof.leaf ⟨0, 1, 15⟩ q107) Cash.Proof.z Cash.Proof.z Cash.Proof.z q137 q138 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q105) (@Eq.refl Bool true)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 15⟩) (⟨8, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q107) (@Eq.refl Bool true)
   have q142 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) (Cash.Proof.leaf ⟨0, 1, 1⟩ q107)
   have q143 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q140 q141 q142) (Cash.L.negD _ _ _ q139 (Cash.L.refute _ _ q136))
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 15⟩) (⟨8, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q107) rfl
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q105) rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 3⟩) (⟨8, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q102) (@Eq.refl Bool true)
   let q147 := Cash.Proof.leaf ⟨8, 0, 0⟩ q105
   let q148 := Cash.Proof.leaf ⟨10, 0, 0⟩ q102
   have q149 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ q8 q147 q148)
   let q150 := Cash.Proof.leaf ⟨1, 0, 1⟩ q107
   have q151 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q147 q148) q150
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q113) rfl
   have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 16) (@Cash.Proof.normAtom ℝ q8 k.r) q152
   have q154 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q153 (@Cash.Proof.ajs ℝ _ _ q116)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q156 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q8 2) q155
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q104) rfl
   have q158 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rdLog K)) q156 q157
   have q159 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (rdLog K) 2) q158
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 1⟩) (⟨8, 0, 0⟩) q109 rfl
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q111 rfl
   have q162 := @Cash.Proof.mulL ℝ _ q116 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨1, 0, 1⟩ q104) q147 q150 (Cash.Proof.node q147 q150) q160 q161 (@Cash.Proof.aj ℝ q8 q147 q150)
   have q163 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q99)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q163 rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q49) rfl
   have q166 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 10) (@Cash.Proof.normAtom ℝ q8 q2) q165
   have q167 := Cash.Proof.normMul _ _ _ _ _ q166 (@Cash.Proof.normAtom ℝ q8 q7) q164
   have q168 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q154 q159 q162) q167 (@Cash.Proof.left0 ℝ _ q147 q150 q148 _ _ (@Cash.Proof.aj ℝ q8 q147 q148) q151)
   have q169 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q170 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q171 := @Cash.Proof.cLeaf ℝ q8 q102 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q172 := @Cash.Proof.both ℝ _ q147 q148 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) (Cash.Proof.leaf ⟨0, 10, 0⟩ q102) Cash.Proof.z Cash.Proof.z Cash.Proof.z q170 q171 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q172 q169 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q168 q173) (@Cash.Proof.azl ℝ _ _)
   have q176 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q177 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q178 := @Cash.Proof.cLeaf ℝ q8 q102 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q179 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) (Cash.Proof.leaf ⟨0, 10, 0⟩ q102) q147 q148 Cash.Proof.z Cash.Proof.z Cash.Proof.z q177 q178 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q179 q176 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 7⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR ℝ q8 q107) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q105) rfl
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 7⟩) (⟨5, 0, 3⟩) (@Cash.Proof.epsR ℝ q8 q102) rfl
   let q184 := Cash.Proof.leaf ⟨5, 0, 3⟩ q102
   have q185 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj ℝ q8 q106 q184)
   have q186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q106 q184) q108
   have q189 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.both ℝ _ q147 q150 _ _ _ _ _ q170 q169 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
   have q190 := @Cash.Proof.left0 ℝ _ q147 q148 (Cash.Proof.leaf ⟨0, 8, 0⟩ q105) Cash.Proof.z q148 q170 (@Cash.Proof.azl ℝ q8 q148)
   have q191 := Cash.Proof.both _ _ _ _ _ _ _ q190 q169 (@Cash.Proof.azr ℝ q8 q148)
   let q192 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node q147 q150)) 1 Cash.Proof.eps
   have q193 := @Cash.Proof.cLeaf ℝ q8 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q194 := Cash.Proof.pre (Cash.L.Lg q148) 1 Cash.Proof.eps
   have q195 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q194)
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q102) rfl
   have q198 := @Cash.Proof.cLeaf ℝ q8 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.cLeaf ℝ q8 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q200 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q192) (Cash.Proof.leaf ⟨0, 1, 0⟩ q194) (Cash.Proof.leaf ⟨0, 1, 0⟩ q192) (Cash.Proof.leaf ⟨1, 0, 0⟩ q194) Cash.Proof.z Cash.Proof.z Cash.Proof.z q198 q199
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q201 := @Cash.L.topD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q192) (Cash.Proof.leaf ⟨0, 1, 0⟩ q194))
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   have q207 := @Cash.Proof.cLeaf ℝ q8 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q99) rfl
   let q213 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q77 q208)
   let q214 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q214) rfl
   have q216 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (@Cash.Proof.normAtom ℝ q8 (q2⁻¹)) q215
   have q217 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 3 q2) q216) (@Cash.Proof.normAtom ℝ q8 q7)
   have q218 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 (q2⁻¹))) (@Cash.Proof.normAtom ℝ q8 (log q2⁻¹))
   have q219 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q77
   have q220 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q220 (@Cash.Proof.left0 ℝ _ _ q100 q77 _ q100 q75 (@Cash.Proof.azl ℝ _ q100)) (@Cash.Proof.azl ℝ q8 q100)
   have q222 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q10 q218 q217 q215 q219 q221
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q214) rfl
   let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
   have q226 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q2))
   have q228 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q229 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q2⁻¹)) q228 (@Cash.Proof.azr ℝ q8 q225)
   have q236 := fun (q233 : q2 ≤ 0) => have q234 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normZero ℝ q8) q51 (@Cash.Proof.azl ℝ _ _)) q233 :); have q235 := (Cash.L.intersect _ 5 2
     (Cash.L.packD _ _ q234) (Cash.L.negD _ _ 1 q50 (Cash.L.packD _ _ q47)) :); (Cash.L.botD _ q235 :)
   have q237 := fun (q224 : Cash.L.D q225 6) => have q232 := (fun (q227 : 0 < q2⁻¹) => have q230 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q229 q227 :); have q231 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q230) q224 :);
     (Cash.L.botD _ q231 :) :); (Or.elim (And.left q226) q232 q236 :)
   have q238 := @Cash.L.weaken ℝ _ q225 1 3 rfl (Cash.L.refute _ _ q237)
   have q239 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q223 q238
   have q240 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q240 (@Cash.Proof.both ℝ _ q77 q208 _ q100 _ _ _ q70 (@Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q243 := fun (q212 : Cash.L.D q213 3) => Cash.L.orClash _ _ _ _ q222 q239 (Cash.L.negD _ _ _ q241 q212)
   have q244 := @Cash.L.unpackD ℝ q8 q213 Cash.Proof.Kind.eq (Cash.L.refute _ _ q243)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) q22 rfl
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 4952⟩) (⟨0, 3125, 4952⟩) (@Cash.Proof.epsR ℝ q8 q69) rfl
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) (@Cash.Proof.epsR ℝ q8 q99) rfl
   have q248 := Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@Cash.Proof.aj ℝ _ _ _)
   have q249 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3125, 4952⟩ q69) (Cash.Proof.leaf
     ⟨3125, 0, 4952⟩ q99))
   have q250 := Cash.Proof.heqMul _ _ _ q244 (Cash.Proof.mulL _ _ _ _ _ _ q245 q248 q249)
   have q253 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
   have q254 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 69314718, 0⟩) (⟨69314719, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q255 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
   have q256 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q257 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3125, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q253 q254 q84) (Cash.Proof.right0 _ _ _ _ _ q255 q256) q257
   have q261 := fun (q1 : ¬0 ≤ (q2 + 16 * k.r) * (rdLog K / 2) + 10 * q2 * q7) => have q175 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q174 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q187 := (Cash.L.posScaleD _ _ _ 2
     (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 7⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q185 q181 q186) (Cash.L.negD _ _ 1 q180 (Cash.L.packD _ _ q175)) :); have q188 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q149 q144 q151) q187 :); have q203 := (fun (q101 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) 5) => have q197 := (@Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) q148 (Cash.Proof.leaf
     ⟨10, 0, 0⟩ Cash.Proof.eps) 5 (@Cash.Proof.hpos ℝ q8 (⟨10, 0, 0⟩) rfl) q196 q101 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q148) q189 q191
     (Cash.Proof.left0 _ _ _ _ _ q193 q195) _ _ _ 7 q197 q143 q188 (Cash.L.negD _ _ _ q200 q201) (@Eq.refl Bool true) :) :); have q206 := (fun (q98 : Cash.L.D q100 5) => Cash.L.Product.conflict _ _ _ q204 1 _ _ (Cash.L.packD _ _ q47) q98
     (Cash.L.refute _ _ q203) (@Eq.refl Bool true) :); have q209 := (@Cash.L.unpackD ℝ q8 q208 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q207 (Cash.L.refute _ _ q206)) :); have q211 := (Cash.Proof.hmul _ _ _ _ _ q209 (@Cash.Proof.hpos ℝ q8
     (⟨3125, 0, 4952⟩) rfl) q210 :); have q251 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q211 q250 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q252 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q97 q251 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q259 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q67 q252 q258 :);
     have q260 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q259 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q31 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q260 :)
   exact Classical.byContradiction q261)

set_option maxHeartbeats 4000000 in
theorem low (P : Setup F S) [Laws P] [Gaussian P] (ι : K →+* F) :
    ∀ᶠ w in atTop, ∀ v ∈ Set.Icc (0:ℝ) 2, ∃ l ∈ (k.wing v).low.lot P ι w,
      l.x ≤ k.starting K ∧ l.d ≤ 12 * log (3/k.base.p) := by
  have u : 1 ≤ log (3/k.base.p) := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                       let q3 := Wing.p k.base
                                       let q4 := log (3 / q3)
                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q6 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                       have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q7
                                       let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                       have q10 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q9
                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q8 q10
                                       have q13 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                       have q14 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                       have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q16 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                       have q17 := Cash.L.log2Upper _ _ q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16)
                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q19 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q19 rfl
                                       have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                                       have q22 := Cash.L.posScaleD _ _ _ 1 q13 q21 (Cash.L.packD _ _ q17)
                                       have q23 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q22
                                       have q24 := @Cash.Proof.hpos ℝ q5 (⟨1067994198368350313, 0, 156249999999⟩) rfl
                                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1067994198368350313, 0, 156249999999⟩) (⟨1067994198368350313, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1067994198368350313, 0, 156249999999⟩) (⟨0, 30815798254, 3124⟩) q19 rfl
                                       have q27 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ _ _ _)
                                       let q28 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                       have q29 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q29
                                       let q31 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                                       have q32 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q32
                                       let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                       let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                                       have q36 := Cash.Proof.normSub _ _ _ _ _ q30 q33 (@Cash.Proof.ajs ℝ q5 q34 q35)
                                       have q37 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 (And.right (And.right (Cash.L.Rules.inv q3)))
                                       have q38 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q39 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                       let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                       have q43 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q41 q42) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q40 (Cash.L.packD _ _ q37))
                                       have q44 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q23 q24 q27) q43 (@Cash.Proof.both ℝ _ _ _ q41 q42 _ _ _ (@Cash.Proof.aj ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ q42)
                                         (@Cash.Proof.aj ℝ _ _ _))
                                       have q45 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                       have q46 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                       have q47 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q48 := Cash.L.log2Lower _ _ q14 (Cash.Proof.left0 _ _ _ _ _ q46 q47)
                                       have q49 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q46 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q51 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q19 rfl
                                       have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                                       have q54 := Cash.L.posScaleD _ _ _ 2 q45 q53 (Cash.L.negD _ _ 1 q50 (Cash.L.packD _ _ q48))
                                       have q55 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q56 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                       have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q58 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q57 q54)
                                       have q59 := @Cash.Proof.hpos ℝ q5 (⟨1067994354618350313, 0, 156249999999⟩) rfl
                                       have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1067994354618350313, 0, 156249999999⟩) (⟨0, 1067994354618350313, 156249999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                       have q61 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1067994354618350313, 0, 156249999999⟩) (⟨30815803207, 0, 3124⟩) q19 rfl
                                       have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                       have q63 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                       have q64 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q65 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q64 rfl
                                       have q66 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q67 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q66 rfl
                                       have q68 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                       have q69 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q70 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q14 q63 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q65 q67 (Cash.Proof.left1 _ _ _ _ _ q68 q69) (@Eq.refl Bool true)
                                       have q71 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q72 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q71 rfl
                                       have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q19 rfl
                                       have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
                                       have q75 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 124999⟩) rfl) q74 (Cash.L.packD _ _ q70)
                                       have q76 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4953, 3124⟩
                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q75
                                       have q77 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨30815803207, 0, 3124⟩) (⟨0, 4953, 3124⟩) (⟨30815798254, 0, 3124⟩) rfl
                                       have q78 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩
                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q79 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1067994354618350313, 156249999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                       have q80 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q77 q78) q79
                                       have q81 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q58 q59 q62) q76 q80
                                       let q83 := Cash.Proof.node q41 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q9)
                                       let q84 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                       have q85 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q84) rfl
                                       have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q85
                                       have q87 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 3 q3) q86) (@Cash.Proof.normAtom ℝ q5 q4)
                                       have q88 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ q5 (q3⁻¹))) (@Cash.Proof.normAtom ℝ q5
                                         (log q3⁻¹))
                                       have q89 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q41
                                       have q90 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                       have q92 := Cash.Proof.left0 _ _ _ _ _ q90 (@Cash.Proof.azl ℝ q5 q91)
                                       have q93 := Cash.Proof.both _ _ _ _ _ _ _ q38 q92 (@Cash.Proof.azl ℝ q5 q91)
                                       have q94 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q63 q88 q87 q85 q89 q93
                                       have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
                                       let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                       have q98 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                       have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q100 (@Cash.Proof.azr ℝ q5 q97)
                                       let q106 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                       have q107 := @Cash.Proof.cLeaf ℝ q5 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q107
                                       have q109 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
                                       have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q108 q109
                                       have q112 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                                         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                                       have q114 := fun (q105 : q3 ≤ 0) => have q111 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 q105 :); have q113 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q111) (Cash.L.negD _ _ 1 q107
                                         (Cash.L.packD _ _ q112)) :); (Cash.L.botD _ q113 :)
                                       have q115 := fun (q96 : Cash.L.D q97 6) => have q104 := (fun (q99 : 0 < q3⁻¹) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 q99 :); have q103 := (Cash.L.intersect _ 1 _
                                         (Cash.L.packD _ _ q102) q96 :); (Cash.L.botD _ q103 :) :); (Or.elim (And.left q98) q104 q114 :)
                                       have q116 := @Cash.L.weaken ℝ _ q97 1 3 rfl (Cash.L.refute _ _ q115)
                                       have q117 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q95 q116
                                       have q118 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q119 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q121 := Cash.Proof.both _ _ _ _ _ _ _ q32 q120 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q123 := fun (q82 : Cash.L.D q83 3) => Cash.L.orClash _ _ _ _ q94 q117 (Cash.L.negD _ _ _ q121 q82)
                                       have q124 := @Cash.L.unpackD ℝ q5 q83 Cash.Proof.Kind.eq (Cash.L.refute _ _ q123)
                                       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q31) rfl
                                       have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 rfl
                                       have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                       have q128 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ _ _ q91)
                                       have q129 := @Cash.Proof.aj ℝ q5 q35 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91)
                                       have q130 := Cash.Proof.heqMul _ _ _ q124 (Cash.Proof.mulL _ _ _ _ _ _ q125 q128 q129)
                                       have q132 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                       have q133 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normOne ℝ q5) q108 (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (spread k)))
                                       have q134 := @Cash.Proof.cLeaf ℝ q5 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q135 := Cash.Proof.both _ _ _ _ _ _ _ q55 q134 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q136 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                       have q137 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q138 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q106)
                                       have q140 := fun (q131 : Cash.L.D q42 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q136 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q137 q138)
                                         (@Cash.Proof.azr ℝ q5 q42) 1 _ 6 _ (Cash.L.packD _ _ q112) q132 (Cash.L.negD _ _ 5 q135 (Cash.L.packD _ _ q133)) q131 (@Eq.refl Bool true)
                                       have q141 := @Cash.L.unpackD ℝ q5 q34 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q29 (Cash.L.refute _ _ q140))
                                       have q142 := Cash.Proof.hadd _ _ _ _ _ q130 q141 (@Cash.Proof.left1 ℝ _ q35 _ q34 _ _ (@Cash.Proof.left1 ℝ _ _ q91 q34 _ _ (@Cash.Proof.ajs ℝ _ q91 q34) (@Cash.Proof.aj ℝ _ _ _))
                                         (@Cash.Proof.aj ℝ _ q35 _))
                                       have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1067994354618350313, 156249999999⟩ Cash.Proof.eps) q35
                                       have q144 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       let q145 := Cash.Proof.node q34 q91
                                       have q146 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q145
                                       have q147 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q118 q144) q146
                                       have q148 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1067994354618350313, 156249999999⟩ Cash.Proof.eps) q35) (Cash.Proof.node (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre
                                         (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q145)
                                       have q149 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q142 (Cash.Proof.both _ _ _ _ _ _ _ q143 q147 q148)
                                       have q150 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1067994198368350313, 0, 156249999999⟩) (⟨0, 1067994354618350313, 156249999999⟩) (⟨0, 1, 0⟩) rfl
                                       have q151 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q152 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q91
                                       have q153 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30815798254, 3124⟩) (⟨30815798254, 0, 3124⟩) rfl
                                       have q154 := Cash.Proof.right0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q5 q91)
                                       have q155 := Cash.Proof.both _ _ _ _ _ _ _ q153 q154 (@Cash.Proof.azl ℝ q5 q91)
                                       have q156 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q150 q32 q151) q155 q152
                                       have q157 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q44 q149 q156
                                       have q158 := Cash.Proof.both _ _ _ _ _ _ _ q55 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                       have q160 := fun (q1 : ¬1 ≤ q4) => have q12 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q159 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                         (Cash.L.unpackD _ _ (Cash.L.packD _ _ q12)) q157 q158 :); (Cash.Proof.hfalse q159 :)
                                       exact Classical.byContradiction q160)
  filter_upwards [Wing.seed P ι (10 * log (3/k.base.p)) (by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                             have q6 := fun (q1 : ¬10 ≤ 10 * log (3 / Wing.p k.base)) => have q4 : ((10 * log (3 / Wing.p k.base)) : ℝ) < 10 := ((not_le.mp q1) :);
                                                               (lt_irrefl _ (by linear_combination q4 + 10 * u : (0 : ℝ) < 0) :)
                                                             exact Classical.byContradiction q6))] with w h v hv
  obtain ⟨x,f,c,d⟩ := h (k.wing v)
  refine ⟨_,⟨x,f,rfl⟩,c.trans ?_,d.trans (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                              have q8 := fun (q1 : ¬10 * log (3 / Wing.p k.base) + 2 ≤ 12 * log (3 / Wing.p k.base)) =>
                                                have q6 : ((12 * log (3 / Wing.p k.base)) : ℝ) < (10 * log (3 / Wing.p k.base) + 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q6 + 2 * u : (0 : ℝ) < 0) :)
                                              exact Classical.byContradiction q8))⟩
  obtain ⟨lo,hi⟩ := k.bounds hv
  have e : 210 * exp (-(10 * log (3/k.base.p))) ≤ k.base.p := by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 208)
                                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                  let q5 := Wing.p k.base
                                                                  let q6 := log (3 / q5)
                                                                  let q7 := -(10 * q6)
                                                                  let q8 := rexp q7
                                                                  let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                  have q10 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                  have q11 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                                  have q12 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q12 rfl
                                                                  have q14 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q15 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q14 rfl
                                                                  have q16 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                                                  have q17 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q18 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨3, 0, 0⟩) rfl) q13 q15
                                                                    (Cash.Proof.left1 _ _ _ _ _ q16 q17) (@Eq.refl Bool true)
                                                                  have q19 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                  have q21 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 198120, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 4953, 3124⟩) q21 rfl
                                                                  have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q24 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 124999⟩) rfl) q23 (Cash.L.packD _ _ q18)
                                                                  have q25 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨0, 4953, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q24
                                                                  have q26 := @Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 69314718⟩) rfl
                                                                  have q27 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q28 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                  have q29 := Cash.L.log2Upper _ _ q10 (Cash.Proof.left1 _ _ _ _ _ q27 q28)
                                                                  have q30 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q21 rfl
                                                                  have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q33 := Cash.L.posScaleD _ _ _ 1 q26 q32 (Cash.L.packD _ _ q29)
                                                                  have q34 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                    (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q33
                                                                  have q35 := @Cash.Proof.hpos ℝ q9 (⟨424113800915705246606953, 0, 9765585937499999⟩) rfl
                                                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨424113800915705246606953, 0, 9765585937499999⟩) (⟨424113800915705246606953, 0, 9765585937499999⟩)
                                                                    (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨424113800915705246606953, 0, 9765585937499999⟩) (⟨0, 48949349521645496, 781246874⟩) q21 rfl
                                                                  have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q39 := @Cash.Proof.hpos ℝ q9 (⟨50000000, 0, 34657358⟩) rfl
                                                                  have q40 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                  have q41 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q42 := Cash.L.log2Lower _ _ q10 (Cash.Proof.left0 _ _ _ _ _ q40 q41)
                                                                  have q43 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q44 := Cash.Proof.both _ _ _ _ _ _ _ q40 q43 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q45 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q21 rfl
                                                                  have q47 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q48 := Cash.L.posScaleD _ _ _ 2 q39 q47 (Cash.L.negD _ _ 1 q44 (Cash.L.packD _ _ q42))
                                                                  have q49 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q50 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                    (⟨50000000, 0, 34657358⟩) rfl
                                                                  have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q52 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                    (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q51 q48)
                                                                  have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨424113800915705246606953, 0, 9765585937499999⟩) (⟨0, 424113800915705246606953, 9765585937499999⟩)
                                                                    (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q54 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨424113800915705246606953, 0, 9765585937499999⟩) (⟨146848050683506004, 0, 2343740624⟩) q21 rfl
                                                                  have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q56 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                                  have q57 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log q5)) q57
                                                                  let q59 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
                                                                  have q60 := @Cash.Proof.cLeaf ℝ q9 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log q5⁻¹)) q60
                                                                  let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                                                  have q63 := @Cash.Proof.ajs ℝ q9 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
                                                                  have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q61 q63) (And.right (And.right (Cash.L.Rules.inv q5)))
                                                                  have q65 := @Cash.Proof.cLeaf ℝ q9 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q66 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                                  let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                                  have q70 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q68 q69) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q67 (Cash.L.packD _ _ q64))
                                                                  have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsR ℝ q9 q59) rfl
                                                                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                  have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q74 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q52 q35 q55) (Cash.Proof.heqMul _ _ _ q70 q73) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                    (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q76 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                                  let q77 := Cash.Proof.leaf ⟨210, 0, 0⟩ q76
                                                                  let q78 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                                                                  let q79 := Cash.Proof.pre (log q8) 1 Cash.Proof.eps
                                                                  let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                                  let q81 := Cash.Proof.node q80 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  let q82 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q81
                                                                  let q83 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q82
                                                                  have q84 := Cash.Proof.mLeaf _ _ _ (⟨210, 0, 0⟩) (⟨1, 0, 0⟩) (⟨210, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q76) (@Eq.refl Bool true)
                                                                  have q85 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q86 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                                                  have q88 := Cash.Proof.left1 _ _ _ _ _ q86 (@Cash.Proof.azr ℝ q9 q87)
                                                                  have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.azl ℝ q9 q87)
                                                                  have q90 := @Cash.Proof.cLeaf ℝ q9 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q91 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q93 := Cash.Proof.both _ _ _ _ _ _ _ q27 q92 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q94 := Cash.Proof.both _ _ _ _ _ _ _ q89 q93 (@Cash.Proof.azr ℝ q9 q87)
                                                                  have q95 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨35, 0, 0⟩) (⟨210, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q96 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q97 := Cash.L.assemble _ _ _ _ _ _ q11 q10 (@Cash.Proof.hpos ℝ q9 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q96 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q98 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                                  have q99 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)
                                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨7, 0, 0⟩) (⟨35, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                  have q101 := Cash.L.assemble _ _ _ _ _ _ q98 q99 (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨7, 0, 0⟩) rfl) q100 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q102 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                    ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q103 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                    ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q104 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                    (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                    ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                  have q105 := Cash.L.assemble _ _ _ _ _ _ q97 q101 (@Cash.Proof.hpos ℝ q9 (⟨6, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨35, 0, 0⟩) rfl) q95
                                                                    (Cash.Proof.both _ _ _ _ _ _ _ q102 q103 q104)
                                                                  have q106 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) (@Cash.Proof.normAtom ℝ _ _)
                                                                  have q107 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q80
                                                                  have q108 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q81
                                                                  have q109 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q82
                                                                  have q110 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q107 q108) q109
                                                                  have q111 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q105 q106 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q77) q84 q110 q94
                                                                  have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨210, 0, 0⟩) (⟨210, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q76) (@Eq.refl Bool true)
                                                                  have q113 := @And.left (0 < q8) (log q8 = q7) (Cash.L.Rules.exp q7)
                                                                  have q114 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q113
                                                                  have q115 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) q77 (Cash.Proof.leaf ⟨210, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q9 (⟨210, 0, 0⟩) rfl) q112
                                                                    (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q114))
                                                                  have q116 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q117 := @Cash.Proof.cLeaf ℝ q9 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q118 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q119 := Cash.Proof.both _ _ _ _ _ _ _ q117 q118 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q120 := Cash.Proof.both _ _ _ _ _ _ _ q116 q119 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q121 := @Cash.Proof.cLeaf ℝ q9 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q122 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q124 := Cash.Proof.both _ _ _ _ _ _ _ q43 q123 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q125 := Cash.Proof.both _ _ _ _ _ _ _ q120 q124 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q127 := fun (q75 : Cash.L.D q83 3) => Cash.L.orClash _ _ _ _ q111 q115 (Cash.L.negD _ _ _ q125 q75)
                                                                  have q128 := @Cash.L.unpackD ℝ q9 q83 Cash.Proof.Kind.eq (Cash.L.refute _ _ q127)
                                                                  have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) q19 rfl
                                                                  have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@Cash.Proof.epsR ℝ q9 q78) rfl
                                                                  have q131 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) q131 rfl
                                                                  have q133 := Cash.Proof.mulL _ _ _ _ _ _ q130 q132 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q134 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 8⟩ q78) (Cash.Proof.leaf ⟨1, 0, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                    ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q135 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                                  have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) q21 rfl
                                                                  have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsR ℝ q9 q79) rfl
                                                                  have q138 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) q138 rfl
                                                                  have q140 := Cash.Proof.mulL _ _ _ _ _ _ q137 q139 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q141 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 8⟩ q79) (Cash.Proof.leaf ⟨1, 0, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                    ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q142 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q141
                                                                  have q143 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q129 q133 q135) (Cash.Proof.mulL _ _ _ _ _ _ q136 q140 q142) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q145 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                                                                  have q146 := @Cash.L.topD ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                  let q147 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                  have q148 := @Cash.Proof.cLeaf ℝ q9 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q148
                                                                  have q150 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q147)
                                                                  have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) q149 q150
                                                                  have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q151 (And.right (And.right (spread k)))
                                                                  have q153 := @Cash.Proof.cLeaf ℝ q9 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q154 := Cash.Proof.both _ _ _ _ _ _ _ q49 q153 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q155 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ q9 (log q5))
                                                                  have q156 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q157 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q147)
                                                                  have q159 := fun (q144 : Cash.L.D q69 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q155 (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q156 q157)
                                                                    (@Cash.Proof.azr ℝ q9 q69) 1 _ 6 _ (Cash.L.packD _ _ q145) q146 (Cash.L.negD _ _ 5 q154 (Cash.L.packD _ _ q152)) q144 (@Eq.refl Bool true)
                                                                  have q160 := @Cash.L.unpackD ℝ q9 q62 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q57 (Cash.L.refute _ _ q159))
                                                                  have q161 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q128 q143) q160 (@Cash.Proof.left1 ℝ _ _ _ q62 _ _ (@Cash.Proof.left0 ℝ _ _ q141 q62 _ _
                                                                    (@Cash.Proof.aj ℝ _ _ q62) (@Cash.Proof.aj ℝ _ _ q141)) (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q162 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨146848050683506004, 0, 2343740624⟩) (⟨1, 0, 8⟩)
                                                                    (⟨16316450104880181, 0, 260415624⟩) rfl
                                                                  have q163 := @Cash.Proof.aLeaf ℝ q9 q56 (⟨10, 0, 8⟩) (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) rfl
                                                                  let q164 := Cash.Proof.leaf ⟨10, 0, 8⟩ q59
                                                                  let q165 := Cash.Proof.leaf ⟨1, 0, 8⟩ q56
                                                                  have q166 := Cash.Proof.left1 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q9 q164 q165)
                                                                  let q167 := Cash.Proof.node q164 q165
                                                                  have q168 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨16316450104880181, 0, 260415624⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q167
                                                                  let q169 := Cash.Proof.node (Cash.Proof.leaf ⟨16316450104880181, 0, 260415624⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q167
                                                                  have q170 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q162 q166 q168) (@Cash.Proof.aj ℝ q9 q169 q141)
                                                                  let q171 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q134
                                                                  have q172 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 424113800915705246606953, 9765585937499999⟩ Cash.Proof.eps) q171
                                                                  have q173 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 424113800915705246606953, 9765585937499999⟩ Cash.Proof.eps) q171) (Cash.Proof.node q169 q141)
                                                                  have q174 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q74 q161 (Cash.Proof.both _ _ _ _ _ _ _ q172 q170 q173)
                                                                  have q175 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨424113800915705246606953, 0, 9765585937499999⟩) (⟨0, 424113800915705246606953, 9765585937499999⟩) rfl
                                                                  have q176 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 424113800915705246606953, 9765585937499999⟩ Cash.Proof.eps) q171 (Cash.Proof.leaf
                                                                    ⟨424113800915705246606953, 0, 9765585937499999⟩ Cash.Proof.eps) Cash.Proof.z q171 q175 (@Cash.Proof.azl ℝ q9 q171)
                                                                  have q177 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48949349521645496, 781246874⟩)
                                                                    (⟨16316450104880181, 0, 260415624⟩) (⟨792995047, 0, 781246874⟩) rfl
                                                                  have q178 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨792995047, 0, 781246874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q167
                                                                  let q179 := Cash.Proof.node (Cash.Proof.leaf ⟨792995047, 0, 781246874⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q167
                                                                  have q180 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q177 q178) (@Cash.Proof.aj ℝ q9 q179 q141)
                                                                  have q181 := @Cash.Proof.aj ℝ q9 q171 (Cash.Proof.node q179 q141)
                                                                  have q182 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) q174 (Cash.Proof.both _ _ _ _ _ _ _ q176 q180 q181)
                                                                  have q183 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q184 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q183 rfl
                                                                  have q185 := Cash.Proof.mLeaf _ _ _ (⟨233946, 0, 0⟩) (⟨1, 0, 0⟩) (⟨233946, 0, 0⟩) q12 rfl
                                                                  have q186 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                                  have q187 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨233946, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q188 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q99 q10 (@Cash.Proof.hpos ℝ q9 (⟨7, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q184 q185
                                                                    (Cash.Proof.left1 _ _ _ _ _ q186 q187) (@Eq.refl Bool true)
                                                                  have q189 := Cash.Proof.mLeaf _ _ _ (⟨233946, 0, 0⟩) (⟨1, 0, 233945⟩) (⟨1, 0, 0⟩) q21 rfl
                                                                  have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 233945⟩) (⟨0, 83333, 233945⟩) q138 rfl
                                                                  have q191 := Cash.Proof.mulL _ _ _ _ _ _ q189 q190 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q192 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 233945⟩) rfl) q191 (Cash.L.packD _ _ q188)
                                                                  have q193 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨0, 83333, 233945⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q192
                                                                  have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25994, 0, 83332⟩) (⟨25994, 0, 83332⟩) q21 rfl
                                                                  have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 233945⟩) (⟨25994, 0, 83332⟩) (⟨0, 1, 8⟩) q138 rfl
                                                                  have q196 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q197 := Cash.Proof.hmul _ _ _ _ _ q193 (@Cash.Proof.hpos ℝ q9 (⟨25994, 0, 83332⟩) rfl) q196
                                                                  let q199 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                  let q200 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨0, 1, 0⟩ q199)) q68
                                                                  let q201 := Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps
                                                                  have q202 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q201) rfl
                                                                  have q203 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 3) (@Cash.Proof.normAtom ℝ q9 (q5⁻¹)) q202
                                                                  have q204 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 3 q5) q203) (@Cash.Proof.normAtom ℝ q9 q6)
                                                                  have q205 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q11 (@Cash.L.linkGiven ℝ _ _ _ _ q68 (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q9 q5)
                                                                    (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q9 (log q5⁻¹))) q204 q202 (@Cash.Proof.aj ℝ _ _ q68)
                                                                    (@Cash.Proof.both ℝ _ _ _ _ q68 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q85 (@Cash.Proof.azl ℝ _ _)) q65 (@Cash.Proof.azr ℝ _ _))
                                                                  have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q201) rfl
                                                                  let q208 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                                                                  have q209 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 q5))
                                                                  have q211 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q212 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (q5⁻¹)) q211 (@Cash.Proof.azr ℝ q9 q208)
                                                                  have q219 := fun (q216 : q5 ≤ 0) => have q217 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ q9) q149
                                                                    (@Cash.Proof.azl ℝ _ _)) q216 :); have q218 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q217) (@Cash.L.negD ℝ _ _ _ 1 q148 (Cash.L.packD _ _ q145)) :);
                                                                    (Cash.L.botD _ q218 :)
                                                                  have q220 := fun (q207 : Cash.L.D q208 6) => have q215 := (fun (q210 : 0 < q5⁻¹) => have q213 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q212 q210 :);
                                                                    have q214 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q213) q207 :); (Cash.L.botD _ q214 :) :); (Or.elim (And.left q209) q215 q219 :)
                                                                  have q221 := @Cash.L.weaken ℝ _ q208 1 3 rfl (Cash.L.refute _ _ q220)
                                                                  have q222 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨3, 0, 0⟩) rfl) q206 q221
                                                                  have q223 := @Cash.Proof.cLeaf ℝ q9 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q224 := Cash.Proof.both _ _ _ _ _ _ _ q116 q223 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q225 := Cash.Proof.both _ _ _ _ _ _ _ q224 q60 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q227 := fun (q198 : Cash.L.D q200 3) => Cash.L.orClash _ _ _ _ q205 q222 (Cash.L.negD _ _ _ q225 q198)
                                                                  have q228 := @Cash.L.unpackD ℝ q9 q200 Cash.Proof.Kind.eq (Cash.L.refute _ _ q227)
                                                                  have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsR ℝ q9 q59) rfl
                                                                  have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 8⟩) (⟨0, 10, 8⟩) q19 rfl
                                                                  have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 8⟩) (⟨10, 0, 8⟩) (@Cash.Proof.epsR ℝ q9 q199) rfl
                                                                  have q232 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ _ _ _)
                                                                  let q233 := Cash.Proof.leaf ⟨0, 10, 8⟩ q59
                                                                  have q234 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨10, 0, 8⟩ q199)) q233
                                                                  have q235 := Cash.Proof.heqMul _ _ _ q228 (Cash.Proof.mulL _ _ _ _ _ _ q232 q229 q234)
                                                                  let q237 := Cash.Proof.node q87 q62
                                                                  have q238 := Cash.Proof.left1 _ _ _ _ _ q66 (@Cash.Proof.azr ℝ q9 q87)
                                                                  have q240 := Cash.Proof.mLeaf _ _ _ (⟨210, 0, 0⟩) (⟨1, 0, 209⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q76) rfl
                                                                  have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 209⟩) (⟨0, 1, 209⟩) (@Cash.Proof.epsR ℝ q9 q147) rfl
                                                                  have q242 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 209⟩ q147)
                                                                  have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 209⟩) (⟨210, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q147) rfl
                                                                  have q245 := Cash.Proof.mulL _ _ _ _ _ _ q112 q244 (@Cash.Proof.aj ℝ _ q77 _)
                                                                  have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@Cash.Proof.epsR ℝ q9 q78) rfl
                                                                  have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                  have q252 := Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q256 := @Cash.Proof.cLeaf ℝ q9 q199 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                  have q257 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q199) rfl
                                                                  have q258 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 10) (@Cash.Proof.normAtom ℝ q9 q6) q257
                                                                  have q259 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q258 q256) (@Cash.Proof.normNeg ℝ _ _ q80 _ (@Cash.Proof.normAtom ℝ _ _) q121) (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q260 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q259 (And.right (Cash.L.Rules.exp q7))
                                                                  have q261 := @Cash.Proof.cLeaf ℝ q9 q199 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                  have q262 := Cash.Proof.both _ _ _ _ _ _ _ q261 q90 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q263 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q199) rfl
                                                                  have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q9 q79) rfl
                                                                  have q265 := Cash.Proof.mulL _ _ _ _ _ _ q263 q264 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q266 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 9⟩) rfl) q265 (Cash.L.negD _ _ 4 q262 (Cash.L.packD _ _ q260))
                                                                  let q267 := Cash.Proof.leaf ⟨1, 0, 0⟩ q199
                                                                  have q268 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q267 (Cash.Proof.leaf ⟨1, 0, 9⟩ q79)) Cash.Proof.Kind.eq q266
                                                                  have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 8⟩) (⟨0, 10, 8⟩) (@Cash.Proof.epsR ℝ q9 q199) rfl
                                                                  have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 10, 8⟩) (⟨0, 1, 8⟩) (@Cash.Proof.epsR ℝ q9 q79) rfl
                                                                  have q271 := Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q272 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                  have q273 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q272 rfl
                                                                  have q274 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q12 rfl
                                                                  have q275 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                                  have q276 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q277 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q98 q10 (@Cash.Proof.hpos ℝ q9 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q273 q274
                                                                    (Cash.Proof.left0 _ _ _ _ _ q275 q276) (@Eq.refl Bool true)
                                                                  have q278 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
                                                                  have q279 := Cash.Proof.both _ _ _ _ _ _ _ q275 q278 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q280 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q131 rfl
                                                                  have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q21 rfl
                                                                  have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q283 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 83332⟩) rfl) q282 (Cash.L.negD _ _ 1 q279 (Cash.L.packD _ _ q277))
                                                                  have q284 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
                                                                  have q285 := Cash.Proof.both _ _ _ _ _ _ _ q118 q284 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q286 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt
                                                                    (Cash.L.negD _ _ _ q285 q283)
                                                                  have q287 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) q131 rfl
                                                                  have q288 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 83332⟩) (⟨1, 0, 8⟩) (⟨64498, 0, 249998⟩) q21 rfl
                                                                  have q289 := Cash.Proof.mulL _ _ _ _ _ _ q287 q288 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q290 := Cash.Proof.hmul _ _ _ _ _ q286 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 8⟩) rfl) q289
                                                                  have q291 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q268 q271) q290 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                  have q292 := @Cash.Proof.cLeaf ℝ q9 q199 (⟨10, 0, 8⟩) (⟨0, 10, 8⟩) rfl
                                                                  have q293 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨0, 10, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  let q294 := Cash.Proof.leaf ⟨1, 0, 8⟩ q78
                                                                  have q295 := @Cash.Proof.aj ℝ q9 q294 (Cash.Proof.leaf ⟨0, 1, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  let q296 := Cash.Proof.node q294 (Cash.Proof.leaf ⟨0, 1, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q297 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 10, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q296
                                                                  have q298 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q292 q293) q295 q297
                                                                  have q299 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨25994, 0, 83332⟩) (⟨64498, 0, 249998⟩)
                                                                    (⟨142480, 0, 249998⟩) rfl
                                                                  let q300 := Cash.Proof.node q233 (Cash.Proof.leaf ⟨0, 1, 8⟩ q56)
                                                                  have q301 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨142480, 0, 249998⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q300
                                                                  let q302 := Cash.Proof.leaf ⟨0, 1, 8⟩ q79
                                                                  have q303 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q302
                                                                  let q304 := Cash.Proof.node (Cash.Proof.leaf ⟨142480, 0, 249998⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q300
                                                                  let q305 := Cash.Proof.node q302 (Cash.Proof.leaf ⟨0, 1, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q306 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q299 q301) q303 (@Cash.Proof.aj ℝ q9 q304 q305)
                                                                  have q307 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 8⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q296)
                                                                    (Cash.Proof.node q304 q305)
                                                                  have q309 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨792995047, 0, 781246874⟩) (⟨142480, 0, 249998⟩)
                                                                    (⟨4953, 0, 3124⟩) rfl
                                                                  have q310 := @Cash.Proof.cLeaf ℝ q9 q59 (⟨10, 0, 8⟩) (⟨0, 10, 8⟩) rfl
                                                                  have q311 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
                                                                  have q312 := Cash.Proof.both _ _ _ _ _ _ _ q310 q311 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q313 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q314 := @Cash.Proof.cLeaf ℝ q9 q79 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
                                                                  have q315 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
                                                                  have q316 := Cash.Proof.both _ _ _ _ _ _ _ q314 q315 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q317 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q309 q312 q313) q316 q313
                                                                  have q318 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q319 := @Cash.Proof.cLeaf ℝ q9 q78 (⟨0, 1, 8⟩) (⟨1, 0, 8⟩) rfl
                                                                  have q320 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
                                                                  have q321 := Cash.Proof.both _ _ _ _ _ _ _ q319 q320 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                  have q322 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q323 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                    ⟨4953, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                  have q324 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q318 q321 q322) q317 q323
                                                                  have q327 := fun (q1 : ¬210 * q8 ≤ q5) => have q239 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 q77 _ _
                                                                    (@Cash.Proof.normMul ℝ _ _ q8 _ _ q77 (@Cash.Proof.normNat ℝ _ 210) (@Cash.Proof.normAtom ℝ q9 q8) q84) q149 (@Cash.Proof.aj ℝ _ q77 _)) (@Cash.Proof.negLE ℝ _ _ q5 q1) :);
                                                                    have q243 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 209⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q240 q241 q242) (Cash.L.packD _ _ q239) :);
                                                                    have q246 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨210, 0, 0⟩) rfl) q245 q243 :); have q248 := (fun (q236 : Cash.L.D q237 6) =>
                                                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q77) q155 (@Cash.Proof.left1 ℝ _ q77 _ _ _ q77 q153 (@Cash.Proof.azr ℝ _ q77)) q238 _ 1 _ _
                                                                    (@Cash.L.posScaleD ℝ _ _ q77 _ 7 (@Cash.Proof.hpos ℝ q9 (⟨210, 0, 0⟩) rfl) q112 (@Cash.L.topD ℝ _ _)) (Cash.L.packD _ _ q145) q246 q236 rfl :);
                                                                    have q249 := (@Cash.L.unpackD ℝ q9 q237 Cash.Proof.Kind.gt (Cash.L.refute _ _ q248) :); have q253 := (Cash.Proof.hmul _ _ _ _ _ q249 (@Cash.Proof.hpos ℝ q9
                                                                    (⟨1, 0, 8⟩) rfl) q252 :); have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q235 q253 (@Cash.Proof.both ℝ _ _ q233 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ q233 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q255 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q197 q254
                                                                    (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                    have q308 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q255 q291 (Cash.Proof.both _ _ _ _ _ _ _ q298 q306 q307) :);
                                                                    have q325 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q182 q308 q324 :); have q326 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q325
                                                                    (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q116 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q326 :)
                                                                  exact Classical.byContradiction q327)
  apply (add_le_add ((k.wing v).target (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Protocols.price k.base))
                                            have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p k.base)) q5
                                            have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))
                                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                            have q11 := fun (q1 : ¬0 < Wing.p k.base) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3)
                                              (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                            exact Classical.byContradiction q11)) k.price lo) e).trans
  have p : (k.wing v).p ≤ 2*k.base.p := by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                            have q8 := fun (q1 : ¬Wing.p (wing k v) ≤ 2 * Wing.p k.base) => have q4 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
                                              have q5 : ((2 * Wing.p k.base) : ℝ) < (Wing.p (wing k v)) := ((not_le.mp q1) :); have q6 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
                                              (lt_irrefl _ (by linear_combination hi + 10000 * q4 + q5 + 9984 * q6 : (0 : ℝ) < 0) :)
                                            exact Classical.byContradiction q8)
  unfold starting
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
   have q22 := fun (q1 : ¬Wing.p (wing k v) * (rdLog K / 2 + 4 * log (3 / Wing.p k.base)) + Wing.p k.base ≤ (Wing.p k.base + 16 * k.r) * (rdLog K / 2) + 10 * Wing.p k.base * log (3 / Wing.p k.base)) =>
     have q7 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q8 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q9 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
     have q11 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q12 : (0 : ℝ) < k.r := ((And.left (spread k)) :); have q13 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
     have q14 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
     have q15 : (((Wing.p k.base + 16 * k.r) * (rdLog K / 2) + 10 * Wing.p k.base * log (3 / Wing.p k.base)) : ℝ) < (Wing.p (wing k v) * (rdLog K / 2 + 4 * log (3 / Wing.p k.base)) + Wing.p k.base) := ((not_le.mp q1) :);
     have q16 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q17 : ((Wing.p k.base) : ℝ) ≤ 1 := ((And.right (And.right (spread k))) :); have q18 : (0 : ℝ) < k.r := ((And.left (spread k)) :);
     have q19 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :); have q20 : (k.r : ℝ) ≤ (Wing.p k.base / 10000) := ((And.left (And.right (spread k))) :);
     (lt_irrefl _ (by linear_combination (1 / 16) * (mul_nonneg (sub_nonneg.mpr hi) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sub_nonneg.mpr q7)) (sub_nonneg.mpr q8))
                        (mul_pos (by norm_num : (0 : ℝ) < 80000) (sub_pos.mpr q9))) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80000) (sub_nonneg.mpr q11)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
                        (sub_nonneg.mpr u)))))) + 6242 * q12 + (3746 / 313) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 626) (sub_pos.mpr q13)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 625)
                        (sub_nonneg.mpr q14)))) (sub_nonneg.mpr u)) + (1 / 8) * q15 + (6250 / 313) * (mul_nonneg (sub_nonneg.mpr q16) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sub_nonneg.mpr q17) (mul_pos
                        (by norm_num : (0 : ℝ) < 10000) (sub_pos.mpr q18))) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr q19)) (sub_nonneg.mpr u))))) + (1950000 / 313) * q20 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q22)

end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
