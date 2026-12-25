-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Plan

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

open Analytic Filter

namespace Plan
variable (p : Plan K)

/-- RMS width, padded. -/
def room (i : p.I) (σ) := p.w i + 2 * exp (-p.prec i σ)

/-- Hartley cube log side accommodating noise. -/
def wall (i : p.I) := p.w i + p.B + 1

variable [Fintype N]

/-- Padded RMS envelope. -/
def Fits (i) (X : α → N → 𝓞 K) :=
  ∀ a σ, RMS (fun l => har σ (X a l)) (exp (p.room i σ))

/-- Noise envelope. -/
def Noise (i : p.I) (X : α → N → 𝓞 K) :=
  (∀ a σ, RMS (fun l => har σ (X a l)) (exp (p.w i))) ∧ Cubic (p.wall i) X

variable {p} {i : p.I} {X : α → N → 𝓞 K}

theorem Noise.comp (h : p.Noise i X) (q : β → α) : p.Noise i (X ∘ q) :=
  ⟨fun _ => h.1 _,h.2.comp q⟩

theorem Noise.fits (h : p.Noise i X) : p.Fits i X :=
  fun a σ => (h.1 a σ).mono (by unfold room; (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 _
                                              let q2 := p.w i
                                              let q3 := rexp q2
                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q5 := -p.prec i σ
                                              let q6 := rexp q5
                                              let q7 := q2 + 2 * q6
                                              let q8 := rexp q7
                                              let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              let q11 := log q8
                                              let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                              let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                              let q14 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                              let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                              have q16 := @And.left (0 < q8) (q11 = q7) (Cash.L.Rules.exp q7)
                                              have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q16
                                              let q18 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                              have q19 := @Cash.Proof.cLeaf ℝ q10 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q8) q19
                                              let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                              let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                              have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q20 (@Cash.Proof.aj ℝ q10 q21 q22)
                                              have q25 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 (log q3))
                                              have q26 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q8) (@Cash.Proof.normAtom ℝ q10 q11)
                                              have q27 := @Cash.Proof.cLeaf ℝ q10 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q28 := @Cash.Proof.left1 ℝ _ q21 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) Cash.Proof.z q21 q27 (@Cash.Proof.azr ℝ q10 q21)
                                              have q29 := @Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                              have q31 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q10 q30)
                                              have q32 := @Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q33 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                                              have q38 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q3)) q38
                                              let q40 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                              let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                              have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q39 (@Cash.Proof.ajs ℝ q10 q41 q15)
                                              have q43 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 (And.right (Cash.L.Rules.exp q2))
                                              have q44 := @Cash.Proof.cLeaf ℝ q10 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q45 := Cash.Proof.both _ _ _ _ _ _ _ q33 q44 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                                              let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                              have q47 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q30 q46) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q45 (Cash.L.packD _ _ q43))
                                              have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q14) rfl
                                              have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q40) rfl
                                              have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ q10 q15 q41)
                                              let q51 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                              have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q51) (@Eq.refl Bool true)
                                              have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 q6) q52
                                              let q54 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
                                              have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q53 (@Cash.Proof.aj ℝ q10 q41 q54)
                                              have q56 := Cash.Proof.normSub _ _ _ _ _ q55 (@Cash.Proof.normNeg ℝ _ q11 q13 _ (@Cash.Proof.normAtom ℝ q10 q11) q32) (@Cash.Proof.ajs ℝ _ _ _)
                                              have q57 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q56 (And.right (Cash.L.Rules.exp q7))
                                              have q58 := @Cash.Proof.cLeaf ℝ q10 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              let q59 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
                                              have q60 := @Cash.Proof.both ℝ _ q41 q54 q46 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q58 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                                              have q61 := Cash.Proof.both _ _ _ _ _ _ _ q29 q60 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                                              have q62 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q13 (Cash.Proof.node q46 q59)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q61 (Cash.L.packD _ _ q57))
                                              have q63 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q5))
                                              have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q51) (@Eq.refl Bool true)
                                              have q65 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q54 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q63))
                                                (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q64
                                              have q66 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q65 (@Cash.Proof.left1 ℝ _ q13 _ q54 q46 _ (@Cash.Proof.left1 ℝ _ q46 q59 q54 _ q46 (@Cash.Proof.cLeaf ℝ _ q51 _ _
                                                (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q46)) (@Cash.Proof.aj ℝ _ q13 q46))
                                              have q67 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q47 q50) q66 (@Cash.Proof.both ℝ _ q15 q41 q13 q46 _ _ _ (@Cash.Proof.ajs ℝ _ q15 q13) q44
                                                (@Cash.Proof.azr ℝ _ _))
                                              have q69 := fun (q1 : ¬q3 ≤ q8) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q9 : Cash.L.D (Cash.Proof.node q13 q15) 5) =>
                                                Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q26 q28 q31 _ 1 1 6 (@Cash.L.topD ℝ q10 q21) (Cash.L.packD _ _ q17) (Cash.L.packD _ _ q24) (Cash.L.negD _ _ _ q34 q9) (@Eq.refl Bool true) :);
                                                have q37 := (@Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q30) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q34 (Cash.L.refute _ _ q36)) :);
                                                have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q67 (@Cash.Proof.both ℝ _ _ q30 q13 q15 _ _ _ q29 q38 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q68 :)
                                              exact Classical.byContradiction q69))


theorem Noise.close (h : p.Noise i X) {Y : α → N → 𝓞 K}
    (c : ∀ a l (σ : Arch K), ‖σ (↑(Y a l - X a l) : K)‖ ≤ exp (p.w i - p.prec i σ)) :
    p.Fits i Y := by
  intro a σ
  have b : exp (p.w i) + 2 * exp (p.w i - p.prec i σ) ≤ exp (p.room i σ) := by
    rw [room,exp_add,sub_eq_add_neg,exp_add]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := rexp (p.w i)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q8 := fun (q1 : ¬q2 + 2 * (q2 * rexp (-p.prec i σ)) ≤ q2 * rexp (2 * rexp (-p.prec i σ))) => have q4 : (0 : ℝ) < q2 := ((exp_pos (p.w i)) :);
       have q5 : ((2 * rexp (-p.prec i σ) + 1) : ℝ) ≤ (rexp (2 * rexp (-p.prec i σ))) := ((add_one_le_exp (2 * rexp (-p.prec i σ))) :);
       have q6 : ((q2 * rexp (2 * rexp (-p.prec i σ))) : ℝ) < (q2 + 2 * (q2 * rexp (-p.prec i σ))) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q4)) (sub_nonneg.mpr q5)) + q6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q8)
  refine ((h.1 a σ).close (by positivity) ?_).mono b
  intro l
  rw [←map_sub,Real.norm_eq_abs]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := fun (q1 : ¬|DFunLike.coe (har σ) (Y a l - X a l)| ≤ 2 * rexp (p.w i - p.prec i σ)) => have q3 : ((‖DFunLike.coe σ (NumberField.RingOfIntegers.val (Y a l - X a l))‖) : ℝ) ≤ (rexp (p.w i - p.prec i σ)) := ((c a l σ) :);
     have q4 : ((2 * rexp (p.w i - p.prec i σ)) : ℝ) < (|DFunLike.coe (har σ) (Y a l - X a l)|) := ((not_le.mp q1) :);
     have q5 : ((|DFunLike.coe (har σ) (Y a l - X a l)|) : ℝ) ≤ (2 * ‖DFunLike.coe σ (NumberField.RingOfIntegers.val (Y a l - X a l))‖) := ((@abs_har_le K qi1 σ (Y a l - X a l)) :);
     (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 + (1 / 2) * q5 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

variable (p) (P)

/-- Envelope entropy caps will hold. -/
def Comfortable (ι : K →+* F) :=
  ∀ m : ℕ, m = 0 ∨ m = 1 → ∃ T : ℝ, 0 ≤ T ∧ Caps P ι m T ∧
    (∀ i, T * exp (-p.w i) ≤ exp (-p.B))

theorem eventually_comfortable [IsGalois ℚ K] [Destruction P] (ι : K →+* F) (B : ℝ) :
    ∃ W : ℝ, ∀ p : Plan K, p.B = B → (∀ i, W ≤ p.w i) → p.Comfortable P ι := by
  obtain ⟨T,h,c⟩ := Destruction.caps (P := P) ι 0
  obtain ⟨T',h',c'⟩ := Destruction.caps (P := P) ι 1
  obtain ⟨W,b⟩ := eventually_atTop.mp
    ((eventually_small T (exp_pos (-B))).and (eventually_small T' (exp_pos (-B))))
  refine ⟨W,?_⟩
  rintro p rfl hw m (rfl|rfl)
  · exact ⟨_,h,c,fun i => (b _ (hw i)).1⟩
  · exact ⟨_,h',c',fun i => (b _ (hw i)).2⟩

variable {p} {P} {ι : K →+* F}


private theorem room_sum (p : Plan K) (i : p.I) {T : ℝ} (ht : 0 ≤ T)
    (b : T * exp (-p.w i) ≤ exp (-p.B)) :
    ∑ σ, (p.room i σ + T * exp (-p.room i σ) + HR.gaussianVol - rdLog K / 2) ≤
    p.shelf i + (p.band i).ell := by
  have e : p.shelf i + (p.band i).ell =
      ∑ σ, ((p.w i + HR.gaussianVol - rdLog K / 2) + 4 * exp (-p.prec i σ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
      nsmul_eq_mul,←Finset.mul_sum,shelf,error,ideal,HR.vol]
    ring
  rw [e]
  refine Finset.sum_le_sum fun σ _ => ?_
  have i : T * exp (-p.room i σ) ≤ exp (-p.prec i σ) := by
    refine ((mul_le_mul_of_nonneg_left ?_ ht).trans b).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 qi2 _
                                                                  let q2 := rexp (-p.B)
                                                                  let q3 := p.prec i σ
                                                                  let q4 := -q3
                                                                  let q5 := rexp q4
                                                                  have q6 := @Encoder.Design.Good.hi _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i σ
                                                                  let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                  let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                  have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q9
                                                                  let q11 := Cash.Proof.pre p.B 1 Cash.Proof.eps
                                                                  let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                  let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                  have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 p.B) q10 (@Cash.Proof.ajs ℝ q7 q12 q13)
                                                                  have q15 := @Cash.Proof.certify _ q7 Cash.Proof.Kind.ge _ _ _ q14 q6
                                                                  have q16 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q17 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                  have q19 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q9 q19 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                  have q21 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q15))
                                                                  have q22 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q13 q12) Cash.Proof.Kind.ge q21
                                                                  let q23 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                                  have q24 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q24
                                                                  let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                                  have q27 := Cash.Proof.normSub _ _ _ _ _ q10 q25 (@Cash.Proof.aj ℝ q7 q13 q26)
                                                                  have q28 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 (And.right (Cash.L.Rules.exp q4))
                                                                  have q29 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q30 := Cash.Proof.both _ _ _ _ _ _ _ q16 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                  have q31 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q30
                                                                    (Cash.L.packD _ _ q28))
                                                                  have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 p.B) q17
                                                                  let q33 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                                  have q34 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q2)) q34
                                                                  have q36 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                                  have q37 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q35 q36) (And.right (Cash.L.Rules.exp (-p.B)))
                                                                  have q38 := @Cash.Proof.cLeaf ℝ q7 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q39 := Cash.Proof.both _ _ _ _ _ _ _ q38 q19 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                  let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                                                  have q41 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q40 q12) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q39 (Cash.L.packD _ _ q37))
                                                                  have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q33) rfl
                                                                  have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
                                                                  have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q45 := Cash.Proof.hadd _ _ _ _ _ q31 (Cash.Proof.heqMul _ _ _ q41 q44) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _)
                                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                                  let q47 := Cash.Proof.node q40 q26
                                                                  have q48 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q4))
                                                                  let q49 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                  have q50 := @Cash.Proof.cLeaf ℝ q7 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q50
                                                                  have q52 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                                                  have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q51 q52
                                                                  have q60 := fun (q1 : ¬q2 ≤ q5) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (Cash.Proof.negLE _ _ _ q1) :); have q56 := (fun (q46 : Cash.L.D q47 6) =>
                                                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q2 _ q40 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ q7 (log q2))) (@Cash.L.linkGiven ℝ _ _ q5 _ _
                                                                    (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ q7 (log q5))) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                                    (@Cash.Proof.left1 ℝ _ q40 q26 _ _ q40 q29 (@Cash.Proof.azr ℝ _ q40)) _ 1 1 _ (@Cash.L.topD ℝ _ _) (Cash.L.packD _ _ q48) (Cash.L.packD _ _ q54) q46 rfl :);
                                                                    have q57 := (@Cash.L.unpackD ℝ q7 q47 Cash.Proof.Kind.gt (Cash.L.refute _ _ q56) :); have q58 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q45 q57
                                                                    (@Cash.Proof.both ℝ _ _ _ q40 q26 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q40 _ _ q38 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q26 _ _ q24 (@Cash.Proof.azr ℝ _ _))
                                                                    (@Cash.Proof.aj ℝ _ _ _)) :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q58 q18 :); (Cash.Proof.hfalse q59 :)
                                                                  exact Classical.byContradiction q60))
    unfold room; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 _
                  let q2 := p.w i
                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q4 := -p.prec i σ
                  let q5 := rexp q4
                  let q6 := -(q2 + 2 * q5)
                  let q7 := rexp q6
                  let q8 := -q2
                  let q9 := rexp q8
                  let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  let q12 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
                  let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                  let q14 := log q7
                  let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                  let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                  have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                    (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q8))
                  let q18 := Cash.Proof.pre q9 1 Cash.Proof.eps
                  have q19 := @Cash.Proof.cLeaf ℝ q11 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q9) q19
                  let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)
                  let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                  have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) q20 (@Cash.Proof.aj ℝ q11 q21 q22)
                  have q25 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ q11 q14)
                  have q26 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 q9) (@Cash.Proof.normAtom ℝ q11 (log q9))
                  have q27 := @Cash.Proof.cLeaf ℝ q11 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q28 := @Cash.Proof.left1 ℝ _ q21 q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) Cash.Proof.z q21 q27 (@Cash.Proof.azr ℝ q11 q21)
                  have q29 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                  have q31 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.azl ℝ q11 q30)
                  have q32 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q33 := @Cash.Proof.cLeaf ℝ q11 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                  have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q9)) q32
                  let q40 := Cash.Proof.pre q2 1 Cash.Proof.eps
                  have q41 := @Cash.Proof.cLeaf ℝ q11 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) q41
                  let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                  have q44 := Cash.Proof.normSub _ _ _ _ _ q42 q39 (@Cash.Proof.ajs ℝ q11 q43 q37)
                  have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 (And.right (Cash.L.Rules.exp q8))
                  have q46 := @Cash.Proof.cLeaf ℝ q11 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q47 := Cash.Proof.both _ _ _ _ _ _ _ q29 q46 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                  have q49 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q13 q48) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q47 (Cash.L.packD _ _ q45))
                  have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
                    (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q4))
                  let q51 := Cash.Proof.pre q5 1 Cash.Proof.eps
                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q51) (@Eq.refl Bool true)
                  have q53 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q50)) (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q52
                  have q54 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q53 (@Cash.Proof.left0 ℝ _ q13 q48 _ _ _ (@Cash.Proof.aj ℝ _ q13 _) (@Cash.Proof.aj ℝ _ _ q48))
                  have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q51) rfl
                  have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q40) rfl
                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q11 q15) rfl
                  have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                  let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                  let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q40) (Cash.Proof.leaf ⟨1, 0, 1⟩ q15)
                  have q61 := Cash.Proof.mulL _ _ _ _ _ _ q55 q58 (@Cash.Proof.aj ℝ q11 q59 q60)
                  have q62 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q51) (@Eq.refl Bool true)
                  let q63 := Cash.Proof.leaf ⟨2, 0, 0⟩ q51
                  have q64 := @Cash.Proof.normMul ℝ _ 2 q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q59 q63 (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normAtom ℝ q11 q5) q62
                  have q65 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) q64 (@Cash.Proof.ajs ℝ q11 q48 q63)
                  have q66 := @Cash.Proof.cLeaf ℝ q11 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                  let q67 := Cash.Proof.leaf ⟨0, 2, 0⟩ q51
                  have q68 := @Cash.Proof.both ℝ _ q63 q48 q67 q43 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q41 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  have q69 := @Cash.Proof.cLeaf ℝ q11 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q14) q69
                  let q71 := Cash.Proof.node q43 q16
                  have q72 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q43 q16) (@Cash.Proof.aj ℝ q11 q67 q71)
                  have q73 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q65 q68) q70 q72
                  have q74 := @And.right (0 < q7) (q14 = q6) (Cash.L.Rules.exp q6)
                  have q75 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q73 q74
                  have q76 := @Cash.Proof.cLeaf ℝ q11 q51 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                  have q77 := Cash.Proof.both _ _ _ _ _ _ _ q46 q33 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  have q78 := @Cash.Proof.both ℝ _ q67 q71 q63 (Cash.Proof.node q48 q30) Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q77 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  have q79 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 1⟩) rfl) q61 (Cash.L.negD _ _ 4 q78 (Cash.L.packD _ _ q75))
                  have q80 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q59 q60) Cash.Proof.Kind.eq q79
                  have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q11 q51) rfl
                  have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q40) rfl
                  have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q15) rfl
                  have q84 := Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@Cash.Proof.aj ℝ q11 q43 q16)
                  have q85 := Cash.Proof.mulL _ _ _ _ _ _ q81 q84 (@Cash.Proof.aj ℝ q11 q67 q71)
                  have q86 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q54 (Cash.Proof.heqMul _ _ _ q80 q85) (@Cash.Proof.both ℝ _ _ q48 q67 q71 q13 q16 _ (@Cash.Proof.left1 ℝ _ q13 q63 q67 _ q13 q66 (@Cash.Proof.azr ℝ _ q13))
                    (@Cash.Proof.right0 ℝ _ q43 q16 q48 _ q16 q41 (@Cash.Proof.azl ℝ _ q16)) (@Cash.Proof.aj ℝ _ q13 q16))
                  have q87 := Cash.Proof.both _ _ _ _ _ _ _ q29 q69 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
                  have q89 := fun (q1 : ¬q7 ≤ q9) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q10 : Cash.L.D (Cash.Proof.node q13 q16) 5) =>
                    Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q26 q28 q31 _ 1 1 6 (@Cash.L.topD ℝ q11 q21) (Cash.L.packD _ _ q17) (Cash.L.packD _ _ q24) (Cash.L.negD _ _ _ q34 q10) (@Eq.refl Bool true) :); have q38 := (@Cash.L.unpackD ℝ q11
                    (Cash.Proof.node q37 q30) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q34 (Cash.L.refute _ _ q36)) :); have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q86 q87 :); (Cash.Proof.hfalse q88 :)
                  exact Classical.byContradiction q89)
  unfold room at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   let q2 := p.w qi3
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := rexp (-p.prec qi3 σ)
   let q5 := q2 + 2 * q4
   let q6 := rexp (-q5)
   let q7 := rdLog K
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q10 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (Cash.L.Rules.exp (-p.prec qi3 σ)))
   let q11 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q11) (@Eq.refl Bool true)
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 q4) q12
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q15 := @Cash.Proof.aj ℝ q9 q14 (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
   have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q13 q15
   let q17 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q18 := Cash.Proof.preL T _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
   have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 T) (@Cash.Proof.normAtom ℝ q9 q6) q19
   have q21 := Cash.Proof.normAdd _ _ _ _ _ q16 q20 (@Cash.Proof.ajs ℝ _ _ _)
   have q22 := Cash.Proof.normAdd _ _ _ _ _ q21 (@Cash.Proof.normAtom ℝ q9 HR.gaussianVol) (@Cash.Proof.ajs ℝ _ _ _)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q23
   let q25 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q25) rfl
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q24 q26
   have q28 := @Cash.Proof.cLeaf ℝ q9 q25 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 q7 2) q27) q28
   have q30 := Cash.Proof.normSub _ _ _ _ _ q22 q29 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q2 _ q14 _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 HR.gaussianVol) (@Cash.Proof.ajs ℝ _ q14 _)) q29 (@Cash.Proof.left0 ℝ _ _ q14 _ _ _
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q14))
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q11) rfl
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q34 := Cash.Proof.leaf ⟨4, 0, 0⟩ q11
   have q35 := @Cash.Proof.normMul ℝ _ 4 q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q33 q34 (@Cash.Proof.normNat ℝ q9 4) (@Cash.Proof.normAtom ℝ q9 q4) q32
   have q36 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q25) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))) (Cash.Proof.node q14 q34)
   have q37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q14 q34) q36
   have q38 := @Cash.Proof.cLeaf ℝ q9 q25 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q39 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q41 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q43 := @Cash.Proof.both ℝ _ q14 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q40 q43 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q45 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q31 q35 q37) q44
   have q46 := @Cash.Proof.aLeaf ℝ q9 q11 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   let q47 := Cash.Proof.leaf ⟨0, 2, 0⟩ q11
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q41 q46 (@Cash.Proof.azl ℝ q9 q47)
   let q49 := Cash.Proof.pre T 1 q17
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q51 := Cash.Proof.left1 _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q9 q50 q47)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q40 q51 (@Cash.Proof.azl ℝ q9 (Cash.Proof.node q50 q47))
   have q54 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normNeg ℝ _ (T * q6) q50 q55 q20 q54) (@Cash.Proof.ajs ℝ q9 q33 q55)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 i
   have q58 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.both ℝ _ q55 q33 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q58 q59 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q61 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.both ℝ _ q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q55 q33 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q61 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q63 := Cash.L.negD _ _ 6 q62 (Cash.L.negD _ _ 5 q60 (Cash.L.packD _ _ q57))
   have q64 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q55 q33) Cash.Proof.Kind.ge q63
   have q65 := @Cash.Proof.aLeaf ℝ q9 q11 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q69 := fun (q1 : ¬q5 + T * q6 + HR.gaussianVol - q7 / 2 ≤ q2 + HR.gaussianVol - q7 / 2 + 4 * q4) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q45 q52)
     (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q67 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q53)) q64 (Cash.Proof.both _ _ _ _ _ _ _ q54 q65 q66) :); have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.L.unpackD _ _ (Cash.L.packD _ _ q10)) q67 q59 :); (Cash.Proof.hfalse q68 :)
   exact Classical.byContradiction q69)

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N]
variable (c : p.Comfortable P ι) {x : Desk P α}
include c

private theorem Comfortable.both {m : ℕ} (hm : m = 0 ∨ m = 1)
    (f : p.Fits i X) (tag : Mark ι (p.band i) m x X) :
    x.H X ≤ lanes N * (p.shelf i + (p.band i).ell - m * (p.band i).ell) := by
  obtain ⟨T,h,a,b⟩ := c m hm
  obtain ⟨y,o,_,vals⟩ := x.image_batch X
  have fit : p.Fits i y.signal := by
    intro s; obtain ⟨r,e⟩ := vals s; rw [e]; exact f r
  rw [←div_le_iff₀' (lane_pos N),←o.e]
  exact (a.rms _ _ (p.good.ratio i) (o.tagged tag) _ fit).trans
    (sub_le_sub (room_sum p i h (b i)) le_rfl)

theorem Comfortable.marked (f : p.Fits i X) (tag : Mark ι (p.band i) 1 x X) :
    x.H X ≤ lanes N * p.shelf i := by simpa using c.both (.inr rfl) f tag

theorem Comfortable.plain (f : p.Fits i X) :
    x.H X ≤ lanes N * (p.shelf i + (p.band i).ell) := by
  have tag : Mark ι (p.band i) 0 x X := by
    intro j v G b _
    have h {R : Type 1} [CommSemiring R] (I : Ideal R) (y : R) : y ∈ I ^ 0 := by simp
    unfold Spectrum.World.Tag; exact h _ _
  simpa using c.both (.inl rfl) f tag

theorem Comfortable.cap (f : p.Fits i X) (tag : Mark ι (p.band i) 1 x X) :
    p.t.eu K N * x.H X ≤ p.limit i := by
  rw [limit,←p.emul (N := N)]
  exact mul_le_mul_of_nonneg_left (c.marked f tag) (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 qi3 _ _ _ qi4
                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos p.t _ _ qi2 _ _ qi4)
                                                        have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu p.t K N)) q5
                                                        have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps))
                                                        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                        have q11 := fun (q1 : ¬0 ≤ Wing.eu p.t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2
                                                          (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                        exact Classical.byContradiction q11))

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
