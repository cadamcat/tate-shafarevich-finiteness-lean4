-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Address
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Padded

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

namespace Plan

variable (p : Plan K)

def targetCenter (i) (l) (m : N → p.M) := p.center i (m l)
def aim (i) (m : N → p.M) (l) := p.goal i (m l)


variable [Fintype N]

/-- Raw source before protocol. -/
structure Raw (P : Setup F S) (ι : K →+* F) (N : Type) [Fintype N] where
  s : p.I → Finset (N → 𝓞 K)
  letters (i) : HR.Alphabet (p.w i) (p.prec i) (s i)
  x : Desk P (Coupon.Symbols s (N → p.M))
  ok : Coupon.DeskOK ι p.band p.w p.prec p.targetCenter x

/-- Lane period needed for a raw source. -/
def period := ∏ i, ∏ σ, HR.spanN (p.prec i σ)

instance : NeZero p.period := ⟨(Finset.prod_pos fun _ _ =>
  Finset.prod_pos fun _ _ => HR.spanN_pos _).ne'⟩

def Available (P : Setup F S) (ι : K →+* F) :=
  ∀ (N : Type) [Fintype N], p.period ∣ Fintype.card N → Nonempty (p.Raw P ι N)


theorem available (P : Setup F S) [Gaussian P] (ι : K →+* F) :
    ∃ T : ℝ, ∀ p : Plan K, (∀ i, T + p.B ≤ p.w i) → p.Available P ι := by
  obtain ⟨T,_,g⟩ := Gaussian.coupon (P := P) ι
  refine ⟨T,fun p b N _ div => ?_⟩
  have d (i σ) : HR.spanN (p.prec i σ) ∣ Fintype.card N := by
    apply dvd_trans _ div
    unfold period
    exact dvd_trans (Finset.dvd_prod_of_mem (fun σ => HR.spanN (p.prec i σ)) (Finset.mem_univ σ))
      (Finset.dvd_prod_of_mem (fun i => ∏ σ, HR.spanN (p.prec i σ)) (Finset.mem_univ i))
  obtain ⟨s,l,x⟩ := g p.band p.w p.prec p.good.ratio p.good.lo p.good.symm d
    (fun i σ => (add_le_add le_rfl (p.good.hi i σ)).trans (b i))
  obtain ⟨x,o⟩ := x p.targetCenter
  exact ⟨s,l,x,o⟩

namespace Raw
variable {p} {ι : K →+* F} (a : p.Raw P ι N)

abbrev alphabet := Coupon.Symbols a.s (N → p.M)
def msg (z : a.alphabet) := z.1
def reading (i) (z : a.alphabet) (l) := Coupon.reading p.targetCenter i l z
def hum (i) (z : a.alphabet) := (z.2 i).val

theorem read (i z l) :
    a.reading i z l = p.center i (a.msg z l) + a.hum i z l := rfl

theorem marked (i) : Mark ι (p.band i) 1 a.x (a.reading i) :=
  fun l => PowerTag.one_iff.mpr (a.ok.tag i l)


theorem inj : Function.Injective (fun z => (a.msg z,fun i => a.hum i z)) := by
  intro z y e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  exact Prod.ext h (funext fun i => Subtype.ext (congrFun k i))

theorem inj_reading : Function.Injective (fun z => (a.msg z,fun i => a.reading i z)) := by
  intro z y e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  refine a.inj (Prod.ext h (funext fun i => funext fun l => ?_))
  have f : a.reading i z l = a.reading i y l := congrFun (congrFun k i) l
  rw [a.read,a.read,h] at f
  exact add_left_cancel f

theorem bound (i z l) (σ : Arch K) :
    ‖σ (↑(a.reading i z l - p.center i (a.msg z l)) : K)‖ ≤ exp (p.w i + p.prec i σ) := by
  rw [a.read,add_sub_cancel_left]
  exact (a.letters i).bound_norm (z.2 i).property σ (p.good.symm i σ) l

theorem noise (i) : p.Noise i (a.hum i) := by
  refine ⟨fun z => (a.letters i).rms (z.2 i).property,?_⟩
  intro z l σ
  apply ((a.letters i).bound (z.2 i).property σ l).trans
  unfold wall
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := p.w i
   let q3 := p.prec i σ
   let q4 := q2 + q3
   let q5 := rexp q4
   let q6 := q2 + p.B + 1
   let q7 := rexp q6
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 1⟩ q10
   let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q16 := Cash.Proof.node q13 q15
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q10) (@Eq.refl Bool true)
   let q18 := log q7
   have q19 := @And.left (0 < q7) (q18 = q6) (Cash.L.Rules.exp q6)
   have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q19
   have q21 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q11 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q17 (Cash.L.packD _ _ q20)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q23 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q22
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q23 q17
   have q25 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q26 := @Cash.Proof.normNeg ℝ _ (q7 / 2) q11 (Cash.Proof.leaf ⟨0, 1, 1⟩ q10) (Eq.trans (@Cash.Rules.div_rule ℝ q9 q7 2) q24) q25
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q26 (@Cash.Proof.aj ℝ _ _ _)
   have q29 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q30 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q29 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q34 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q38 := @Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 69314718⟩) rfl
   have q39 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q40 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q42 := Cash.L.log2Upper _ _ q39 (Cash.Proof.left1 _ _ _ _ _ q40 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q44 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q44 rfl
   have q46 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ _ _ _)
   have q47 := Cash.L.posScaleD _ _ _ 1 q38 q46 (Cash.L.packD _ _ q42)
   have q48 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q47
   have q49 := @Cash.Proof.hpos ℝ q9 (⟨1063470849632879, 0, 49999999⟩) rfl
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q44 rfl
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := @And.right (0 < q5) (log q5 = q4) (Cash.L.Rules.exp q4)
   have q54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 q3) (@Cash.Proof.ajs ℝ _ _ _)
   have q55 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q55
   let q57 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q59 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q61 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q58 q60) q15
   have q62 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q54 q56 q61) q53
   have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q48 q49 q52) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q62)) (@Cash.Proof.both ℝ _ _ _ _ q15 _ _ _ (@Cash.Proof.right0 ℝ _ q58 q60 _ _ _
     (@Cash.Proof.aj ℝ _ _ q58) (@Cash.Proof.aj ℝ _ _ q60)) (@Cash.Proof.aj ℝ _ _ q15) (@Cash.Proof.aj ℝ _ _ _))
   let q64 := Cash.Proof.pre p.B 1 Cash.Proof.eps
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q66 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 p.B) (@Cash.Proof.aj ℝ q9 q60 q65)
   have q67 := @Cash.Proof.ajs ℝ q9 q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q60
   have q69 := Cash.Proof.left0 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q9 q68 q65)
   have q70 := Cash.Proof.normAdd _ _ _ _ _ q66 (@Cash.Proof.normOne ℝ q9) q69
   let q71 := Cash.Proof.pre q18 1 Cash.Proof.eps
   have q72 := @Cash.Proof.cLeaf ℝ q9 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q18) q72
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q75 := @Cash.Proof.aj ℝ q9 q68 (Cash.Proof.node q65 q74)
   have q76 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q65 q74) q75
   have q77 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q70 q73 q76) (And.right (Cash.L.Rules.exp q6))
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q59) rfl
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q64) rfl
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q71) (@Eq.refl Bool true)
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q84 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q83
   let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q83
   have q86 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)) q85
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q80 (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q84) q86
   have q88 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q77)) q87
   have q89 := @Cash.Proof.cLeaf ℝ q9 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := @Cash.Proof.aLeaf ℝ q9 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) rfl
   have q91 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) q58
   let q92 := Cash.Proof.node (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) q58
   have q93 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) q92 q90 q91
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q93 q89 (@Cash.Proof.azr ℝ q9 q92)
   let q95 := Cash.Proof.node q15 q85
   have q96 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 30685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q95
   have q97 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q15 q85) q96
   have q98 := @Cash.Proof.aj ℝ q9 q92 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 30685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q95)
   have q99 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q63 q88 (Cash.Proof.both _ _ _ _ _ _ _ q94 q97 q98)
   have q100 := @Cash.Proof.hpos ℝ q9 (⟨50000000, 0, 34657358⟩) rfl
   have q101 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q102 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q103 := Cash.L.log2Lower _ _ q39 (Cash.Proof.left0 _ _ _ _ _ q101 q102)
   have q104 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q101 q104 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q44 rfl
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ _ _)
   have q109 := Cash.L.posScaleD _ _ _ 2 q100 q108 (Cash.L.negD _ _ 1 q105 (Cash.L.packD _ _ q103))
   have q110 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q112 := Cash.Proof.both _ _ _ _ _ _ _ q110 q111 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q113 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q112 q109)
   have q114 := @Cash.Proof.hpos ℝ q9 (⟨1063470799632879, 0, 49999999⟩) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q44 rfl
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
   let q119 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q13) q74
   have q120 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ q9 q18)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q122 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q39 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q121 q40
   have q123 := @Cash.Proof.ajs ℝ q9 q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q124 := @Cash.Proof.cLeaf ℝ q9 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := Cash.Proof.left0 _ _ _ _ _ q104 (@Cash.Proof.azl ℝ q9 q13)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q124 (@Cash.Proof.azr ℝ q9 q13)
   have q127 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q120 q122 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q11) q17 q123 q126
   have q129 := fun (q118 : Cash.L.D q119 3) => Cash.L.orClash _ _ _ _ q127 (@Cash.L.posScaleD ℝ _ _ q11 _ 3 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q17 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ _ q20))) q118
   have q130 := @Cash.L.unpackD ℝ q9 q119 Cash.Proof.Kind.eq (Cash.L.refute _ _ q129)
   have q131 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨30685281, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30685282, 0, 0⟩) rfl
   have q132 := Cash.Proof.right0 _ _ _ _ _ q131 (@Cash.Proof.aj ℝ _ _ q13)
   let q133 := Cash.Proof.node (Cash.Proof.leaf ⟨30685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q13
   have q134 := Cash.Proof.right0 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q9 q133 q74)
   have q135 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node q133 q74)
   have q136 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q113 q114 q117) q130 (Cash.Proof.left1 _ _ _ _ _ q134 q135)
   have q137 := @Encoder.Design.Good.hi _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i σ
   have q138 := @Cash.Proof.cLeaf ℝ q9 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q138
   let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 p.B) q139 (@Cash.Proof.ajs ℝ q9 q65 q140)
   have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q141 q137
   have q143 := @Cash.Proof.cLeaf ℝ q9 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := Cash.Proof.both _ _ _ _ _ _ _ q143 q144 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q146 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q138 q146 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q148 := Cash.L.negD _ _ 6 q147 (Cash.L.negD _ _ 5 q145 (Cash.L.packD _ _ q142))
   have q149 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q140 q65) Cash.Proof.Kind.ge q148
   have q150 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q136 q149 (@Cash.Proof.both ℝ _ _ _ q140 q65 _ _ _ (@Cash.Proof.aj ℝ _ _ q140) (@Cash.Proof.left1 ℝ _ q133 q74 q65 _ _ (@Cash.Proof.ajs ℝ _ q74 q65) (@Cash.Proof.aj ℝ _ q133 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q151 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) rfl
   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q151 q138 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q153 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685282, 0, 0⟩) rfl
   have q154 := Cash.Proof.right0 _ _ _ _ _ q153 (@Cash.Proof.azl ℝ q9 q13)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q146 q72 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q156 := @Cash.Proof.left1 ℝ _ q15 q85 (Cash.Proof.node q65 q74) Cash.Proof.z q15 q155 (@Cash.Proof.azr ℝ q9 q15)
   have q157 := Cash.Proof.both _ _ _ _ _ _ _ q154 q156 (@Cash.Proof.aj ℝ q9 q13 q15)
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q152 q157 (@Cash.Proof.azl ℝ q9 q16)
   have q159 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q99 q150 q158
   have q161 := fun (q1 : ¬q5 ≤ q7 / 2) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Cash.Proof.negLE ℝ _ q5 _ q1) :); have q33 := (fun (q8 : Cash.L.D q16 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q11) (@Cash.L.linkGiven ℝ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q11 _ _ q11 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.left1 ℝ _ q13 q15 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azr ℝ _ q13)) _ _ 2 _ q21 (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 1 q31 (Cash.L.packD _ _ q28)) q8 rfl :);
     have q37 := (@Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q33)) :);
     have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q159 (@Cash.Proof.both ℝ _ _ _ q13 q15 _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q55 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q160 :)
   exact Classical.byContradiction q161)

end Raw
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
