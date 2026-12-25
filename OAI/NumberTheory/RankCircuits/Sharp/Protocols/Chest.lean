-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Mixing
public import OAI.NumberTheory.RankCircuits.Analytic.Box
public import OAI.NumberTheory.RankCircuits.Sharp.Encoder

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

theorem alphabet_cap [Finite A] [Finite α] [Nonempty α] (f : α → A) :
    Config.rangeLog f ≤ log (Nat.card A) :=
  log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ (Subtype.val_injective (p := Set.range f)))

theorem H_cap [Laws P] [Finite A] (x : Desk P α) (f : α → A) :
    x.H f ≤ log (Nat.card A) :=
  have := x.finite
  have := x.nonempty
  x.H_le f |>.trans (alphabet_cap _)

variable {N : Type}

theorem H_support [Laws P] [Fintype N] (x : Desk P α) (f : α → N → A) (s : Finset A)
    (h : ∀ a i, f a i ∈ s) :
    x.H f ≤ Fintype.card N * log s.card := by
  classical
  let g (a : α) (i) : ↥s := ⟨f a i, h a i⟩
  have cut : x.H f ≤ x.H g :=
    x.ctx.ent_comp_le (fun (v : N → ↥s) i => (v i).val) g
  apply (cut.trans (H_cap _ _)).trans_eq
  simp [Nat.card_eq_fintype_card, log_pow]

variable {K : Type} [Field K] [NumberField K]

/-- Vector signal in a Hartley cube. -/
def Cubic (v : ℝ) (X : α → N → 𝓞 K) := ∀ a i, Encoder.Cube v (X a i)


theorem deg_one (K : Type) [Field K] [NumberField K] : (1:ℝ) ≤ finrank ℚ K :=
  by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))



theorem lane_pos (N : Type) [Fintype N] [Nonempty N] :
    (0 : ℝ) < Fintype.card N := by positivity

scoped notation:max "dimℚ " K:arg => ((finrank ℚ K : ℕ) : ℝ)
scoped notation:max "lanes " N:arg => (Fintype.card N : ℝ)

def chest (K : Type) [Field K] [NumberField K] (w : ℝ) :=
  HR.ball (K := K) 0 (exp w)

variable {u v w : ℝ}

theorem mem_chest {a : 𝓞 K} : a ∈ chest K w ↔ Encoder.Cube w a := by
  simp [chest,HR.mem_ball,Encoder.Cube]

theorem chest_exp (h : 4 * HR.rad K ≤ exp w) :
    (chest K w).Nonempty ∧
    |log (chest K w).card - dimℚ K * (w - rdLog K / 2)| ≤
      dimℚ K * (4 * HR.rad K / exp w) :=
  HR.ball_exp 0 w h

namespace Cubic
variable {X : α → N → 𝓞 K} {Y : β → N → 𝓞 K}

section
omit [NumberField K]

theorem comp (h : Cubic w X) (f : β → α) : Cubic w (X ∘ f) :=
  fun _ => h _

theorem mono (h : Cubic u X) (le : u ≤ v) : Cubic v X := by
  intro a i σ
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := |DFunLike.coe (har σ) (X a i)|
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp u))) q4
   have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps))
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 u) q5 q6
   have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q7 (And.right (Cash.L.Rules.exp u))
   let q10 := Cash.Proof.pre (rexp u) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) 1 Cash.Proof.eps)
   let q12 := Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q13 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
   have q15 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp u)) (@Cash.Proof.normAtom ℝ q3 (log (rexp u)))
   have q16 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q19 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q16 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q17 q18
   have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.left1 _ _ _ _ _ q22 (@Cash.Proof.azr ℝ q3 q11)
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q21 (@Cash.Proof.azr ℝ q3 q11)
   have q25 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q15 q19 q13 q14 q20 q24
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp u)) q26 q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (And.left (Cash.L.Rules.exp u))
   have q30 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q14 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q29))
   have q31 := fun (q9 : Cash.L.D q12 3) => Cash.L.orClash _ _ _ _ q25 q30 q9
   have q32 := @Cash.L.unpackD ℝ q3 q12 Cash.Proof.Kind.eq (Cash.L.refute _ _ q31)
   have q33 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q35 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) 1 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 (@Eq.refl Bool true)
   have q39 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps))
   have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp u)) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q41 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q38 q36 q39) q34 q40
   have q42 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q45 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ v u _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normNeg ℝ _ u _ _ (@Cash.Proof.normAtom ℝ q3 u) q42) (@Cash.Proof.ajs ℝ _ _ _)) le
   have q49 := Cash.L.negD _ _ 6 q44 (Cash.L.negD _ _ 5 q47 (Cash.L.packD _ _ q48))
   have q50 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))) Cash.Proof.Kind.ge q49
   have q51 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q32 q41) q50 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   let q53 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
   let q54 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q53)) 1 Cash.Proof.eps
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q56 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q57 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q53)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
   have q59 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) (@Cash.Proof.normAtom ℝ q3 (log (rexp v)))
   have q60 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q61 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
   have q63 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q61 q62) q21 q63
   have q65 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q59 q19 q57 q58 q60 q64
   have q66 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) q26 q66
   have q68 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (And.left (Cash.L.Rules.exp v))
   have q69 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q58 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q68))
   have q70 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q72 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q75 := fun (q52 : Cash.L.D q56 3) => Cash.L.orClash _ _ _ _ q65 q69 (Cash.L.negD _ _ _ q73 q52)
   have q76 := @Cash.L.unpackD ℝ q3 q56 Cash.Proof.Kind.eq (Cash.L.refute _ _ q75)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q78 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q78 rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q54) rfl
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q83 := Cash.Proof.heqMul _ _ _ q76 (Cash.Proof.mulL _ _ _ _ _ _ q81 q77 q82)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp v))) q70) (@Cash.Proof.ajs ℝ _ _ _)) (And.right
     (Cash.L.Rules.exp v))
   have q85 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q61 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q84)
   have q86 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q85
   have q87 := Cash.Proof.hadd _ _ _ _ _ q83 q86 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q61 q62) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q88 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q51 q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _))
   let q90 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   let q92 := Cash.Proof.node q11 q91
   have q93 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q94 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q14 q93
   have q96 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q58 (Cash.L.packD _ _ q68)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q98 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q97
   have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) q98 q58
   have q100 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (rexp v) 2) q99
   have q101 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q100 q101) (@Cash.Proof.aj ℝ _ _ _)
   have q104 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q105 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q104 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q107 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (log q2))
   have q108 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q53)
   have q109 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @Cash.Proof.cLeaf ℝ q3 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q91)
   have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp u)) q98 q14))
     (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q3 q2) q105) (@Cash.Proof.ajs ℝ _ _ _)) (h a i σ)
   have q115 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q109 q115 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q117 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q105 q117 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q119 := Cash.L.negD _ _ 6 q118 (Cash.L.negD _ _ 5 q116 (Cash.L.packD _ _ q114))
   have q120 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)
   have q121 := Cash.Proof.left1 _ _ _ _ _ q110 (@Cash.Proof.azr ℝ q3 q11)
   have q128 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q110 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q134 := fun (q1 : ¬q2 ≤ rexp v / 2) => have q103 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q102 (Cash.Proof.negLE _ _ _ q1) :); have q113 := (fun (q95 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q57 q107 (Cash.Proof.left0 _ _ _ _ _ q109 q108) (Cash.Proof.left1 _ _ _ _ _ q110 q63) _ _ 2 _ q96 q95 (Cash.L.negD _ _ 1 q106
     (Cash.L.packD _ _ q103)) q111 (@Eq.refl Bool true) :); have q123 := (fun (q89 : Cash.L.D q92 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q107 (Cash.Proof.left0 _ _ _ _ _ q109 q120) q121 _ _ 5 _ q94 (Cash.L.refute _ _ q113) q119 q89
     (@Eq.refl Bool true) :); have q124 := (@Cash.L.unpackD ℝ q3 q92 Cash.Proof.Kind.ge (Cash.L.refute _ _ q123) :); have q127 := (fun (q125 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) q91) 5) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ q57 q107 (Cash.Proof.left0 _ _ _ _ _ q109 q108) (Cash.Proof.left1 _ _ _ _ _ q110 q63) _ _ 2 _ q96 (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 1 q106 (Cash.L.packD _ _ q103)) q125 rfl :);
     have q130 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ q90)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q129 (Cash.L.refute _ _ q127)) :); have q131 := (Cash.Proof.hadd _ _ _ _ _ q124 q130
     (@Cash.Proof.both ℝ _ q11 q91 q55 _ _ _ _ (@Cash.Proof.aj ℝ _ q11 q55) q110 (@Cash.Proof.azr ℝ _ _)) :); have q132 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q88 q131 (@Cash.Proof.both ℝ _ _ _ q11 q55 _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ q11 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q55 _ _ q128 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q133 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q8)) q132 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q42 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q133 :)
   exact Classical.byContradiction q134)


theorem neg (h : Cubic w X) : Cubic w (-X) := by
  intro a i σ
  simpa using h a i σ

theorem add {Y : α → N → 𝓞 K} (x : Cubic u X) (y : Cubic v Y)
    (h : exp u + exp v ≤ exp w) : Cubic w (X + Y) := by
  intro a i σ
  rw [Pi.add_apply,Pi.add_apply,map_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (har σ) (X a i)
   let q3 := DFunLike.coe (har σ) (Y a i)
   let q4 := q2 + q3
   let q5 := |q4|
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := |q4|
   have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.ajs ℝ _ _ _)
   let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q11
   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q16 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q18 := Cash.Proof.normSub _ _ _ _ _ q9 q12 (@Cash.Proof.ajs ℝ q7 q16 q17)
   have q20 := fun (q6 : q8 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q6
   have q22 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.both ℝ _ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) Cash.Proof.z Cash.Proof.z Cash.Proof.z q22 q23 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q25 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q9 q24) q12 (@Cash.Proof.ajs ℝ q7 q25 q17)
   have q28 := fun (q21 : q8 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q21
   have q29 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
   have q31 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ q3 q14 _ (@Cash.Proof.normAtom ℝ q7 q3) q22) (@Cash.Proof.ajs ℝ _ _ _)) q31
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q34 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q33
   let q35 := Cash.Proof.pre (rexp u) 1 Cash.Proof.eps
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q35) rfl
   have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp u)) q34 q36
   have q38 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (rexp u) 2) q37
   let q39 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) q40
   have q42 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q38 q41 q42) (x a i σ)
   let q44 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp u)) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) q47
   let q49 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
   have q50 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q51 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35))
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp w)) q48 (Cash.Proof.right1 _ _ _ _ _ q50 q51)
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 h
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q44) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q49) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q35) rfl
   have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q49) (Cash.Proof.leaf ⟨0, 1, 1⟩ q35)
   have q58 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q49) (Cash.Proof.leaf ⟨0, 1, 1⟩ q35))
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q54 (Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57) q58
   have q60 := Cash.Proof.hmul _ _ _ _ _ q53 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q59
   have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp w)) q34 q55
   have q62 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (rexp w) 2) q61
   have q63 := @Cash.Proof.cLeaf ℝ q7 q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.normNeg _ _ _ q62 q63) (@Cash.Proof.aj ℝ _ _ _)
   have q68 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q7 q2) q23) (@Cash.Proof.aj ℝ _ _ _)) q68
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q44) rfl
   have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp v)) q34 q70
   have q72 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (rexp v) 2) q71
   let q73 := Cash.Proof.pre |q3| 1 Cash.Proof.eps
   have q74 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q3|)) q74
   let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   have q77 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q44) q76
   have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q72 q75 q77) (y a i σ)
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q81 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q44) q17
   have q82 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) Cash.Proof.z q76 q82 (@Cash.Proof.azl ℝ q7 q76)
   have q84 := Cash.Proof.right1 _ _ _ _ _ q83 (@Cash.Proof.aj ℝ q7 q14 q76)
   let q85 := Cash.Proof.node q14 q76
   have q86 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q80 q81) q85
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q80 q81) q84 q86
   have q89 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q11 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q89 q91 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q93 := Cash.Proof.right0 _ _ _ _ _ q92 (@Cash.Proof.azl ℝ q7 q85)
   have q98 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
   have q99 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q22
   have q101 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q73) q14
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q3|)) (Cash.Proof.normNeg _ _ _ q100 q99) q101
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (And.left q98)
   have q104 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
   have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q80 _ _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ q7 q2) q23) q82)
     (@Cash.Proof.aj ℝ _ q80 _)) (And.left q104)
   have q112 := fun (q1 : ¬q5 ≤ rexp w / 2) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (Cash.Proof.negLE _ _ _ q1) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q60 q65 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q63 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q66 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q35 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q96 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17 q16)) => have q79 := (Cash.Proof.hadd _ _ _ _ _ q30 q78
     (@Cash.Proof.both ℝ _ q17 q16 _ q76 _ _ _ (@Cash.Proof.ajs ℝ _ q17 _) (@Cash.Proof.left1 ℝ _ q14 _ q76 _ _ (@Cash.Proof.aj ℝ _ _ q76) (@Cash.Proof.aj ℝ _ q14 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q69 q79 q87 :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q67 q88 q93 :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q94
     (@Cash.Proof.both ℝ _ _ _ q14 q76 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) q74 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :) :); have q110 := (fun (q97 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q17 q25)) => have q106 := (Cash.Proof.hadd _ _ _ _ _ q97 q78 (@Cash.Proof.both ℝ _ q17 q25 _ q76 q81 _ _ (@Cash.Proof.ajs ℝ _ q17 _) (@Cash.Proof.left1 ℝ _ _ _ q76 _ _ (@Cash.Proof.aj ℝ _ _ q76)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q81 _)) :); have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q105 q106 (@Cash.Proof.both ℝ _ q80 _ q81 _ _ _ _ (@Cash.Proof.aj ℝ q7 q80 q81) (@Cash.Proof.right1 ℝ _ _ _ _ q76 _
     (@Cash.Proof.right0 ℝ _ _ q76 _ _ q76 q23 (@Cash.Proof.azl ℝ q7 q76)) (@Cash.Proof.aj ℝ _ _ q76)) (@Cash.Proof.aj ℝ _ _ _)) :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q67 q107
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q92 (@Cash.Proof.azl ℝ _ _)) :); have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q103 q108 (@Cash.Proof.both ℝ _ q14 _ _ q76 _ _ _ q22 q74 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q109 :) :); (Or.elim (Or.imp q20 q28 (And.right q29)) q96 q110 :)
   exact Classical.byContradiction q112)

theorem joined (x : Cubic u X) (y : Cubic v Y)
    (h : exp u + exp v ≤ exp w) : Cubic w (join X Y) :=
  (x.comp Prod.fst).add (y.comp Prod.snd) h

end

theorem cap [Fintype N] [Laws P] (x : Cubic w X) (d : Desk P α)
    (h : 4 * HR.rad K ≤ exp w) :
    d.H X ≤ lanes N * (dimℚ K * (w - rdLog K / 2 + 4 * HR.rad K / exp w)) := by
  refine (H_support d X (chest K w) (fun a i => mem_chest.mpr (x a i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   have q2 := @NumberField.to_charZero _ _ qi2
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q5 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (log (Nat.cast (Finset.card (chest K w))) - Nat.cast (finrank ℚ K) * (w - rdLog K / 2))
   have q10 := fun (q1 : ¬log (Nat.cast (Finset.card (chest K w))) ≤ Nat.cast (finrank ℚ K) * (w - rdLog K / 2 + 4 * HR.rad K / rexp w)) =>
     have q6 : ((log (Nat.cast (Finset.card (chest K w))) - Nat.cast (finrank ℚ K) * (w - rdLog K / 2)) : ℝ) ≤ (|log (Nat.cast (Finset.card (chest K w))) - Nat.cast (finrank ℚ K) * (w - rdLog K / 2)|) := ((And.left (And.right q5)) :);
     have q7 : ((Nat.cast (finrank ℚ K) * (w - rdLog K / 2 + 4 * HR.rad K / rexp w)) : ℝ) < (log (Nat.cast (Finset.card (chest K w)))) := ((not_le.mp q1) :);
     have q8 : ((|log (Nat.cast (Finset.card (chest K w))) - Nat.cast (finrank ℚ K) * (w - rdLog K / 2)|) : ℝ) ≤ (Nat.cast (finrank ℚ K) * (4 * HR.rad K / rexp w)) := ((And.right (@chest_exp _ _ qi2 _ h)) :);
     (lt_irrefl _ (by linear_combination q6 + q7 + q8 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q10)

end Cubic


variable (P) (N) [Fintype N] [Laws P]

omit [NumberField K] in
theorem full (s : Finset (𝓞 K)) (ne : s.Nonempty) :
    ∃ x : Batch.On P K N, (∀ a i, x.signal a i ∈ s) ∧
      x.desk.e = lanes N * log s.card ∧ x.desk.ht = 0 := by
  classical
  have : Nonempty ↥s := ne.to_subtype
  obtain ⟨x,e,h⟩ := Grading.fresh (P := P) (N → ↥s)
  refine ⟨⟨_,x,fun f i => (f i).val,
    fun _ _ eq => funext (fun i => Subtype.ext (congrFun eq i))⟩,fun f i => (f i).property,?_,h⟩
  change x.e = _
  simp [e,Nat.card_eq_fintype_card,log_pow]

theorem full_cube (h : 4 * HR.rad K ≤ exp w) :
    ∃ x : Batch.On P K N, Cubic w x.signal ∧
      x.desk.e = lanes N * log (chest K w).card ∧ x.desk.ht = 0 := by
  obtain ⟨x,c,e⟩ := full P N _ (chest_exp h).1
  exact ⟨x,fun a i => mem_chest.mp (c a i),e⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
