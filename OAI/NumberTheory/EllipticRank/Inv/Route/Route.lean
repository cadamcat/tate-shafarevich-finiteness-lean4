-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

/-- Copies per unit: large batch and clears discount denominator. -/
abbrev stride (P : Palette) := P.s.T^12 * P.s.l

variable (r)

/-- A route, tracking cumulative slow and fast units and fast step count.

A slow step does one unit; a fast step may do more. Each unit
corresponds to T^12·l copies of its job pool.
A step needs all inputs simultaneously and returns all outputs (undiscounted). -/
inductive Route (a : P.Cargo) : P.Cargo → ℕ → ℕ → ℕ → Prop
  | nil : Route a a 0 0 0
  | step {s f i} (fast : Bool) (k : ℕ)
      (pos : 0 < k)
      (slow : fast = false → k = 1)
      (carry : P.Cargo)
      (prev : Route a (carry + (k * (stride P)) • r.load fast) s f i) :
      Route a (carry + (k * (stride P)) • r.unload fast)
        (s + (if fast then 0 else 1))
        (f + (if fast then k else 0))
        (i + (if fast then 1 else 0))

/-- Can deliver at least b. -/
def Can (a b : P.Cargo) (s f i : ℕ) : Prop := ∃ c, b ≤ c ∧ r.Route a c s f i

variable {r}
variable {a b c : P.Cargo} {s f i s' f' i' : ℕ}

theorem Route.trans (p : r.Route a b s f i) (q : r.Route b c s' f' i') :
    r.Route a c (s+s') (f+f') (i+i') := by
  induction q with
  | nil => exact p
  | step fast k pos slow carry _ ih =>
    simpa only [add_assoc] using Route.step fast k pos slow carry ih

theorem Route.carry (p : r.Route a b s f i) (c : P.Cargo) :
    r.Route (c+a) (c+b) s f i := by
  induction p with
  | nil => exact .nil
  | step fast k pos slow d _ ih =>
    rw [← add_assoc] at ih ⊢
    exact Route.step fast k pos slow _ ih

theorem Route.can (p : r.Route a b s f i) : r.Can a b s f i :=
  ⟨_,le_rfl,p⟩

namespace Can

theorem carry (p : r.Can a b s f i) (c : P.Cargo) :
    r.Can (c+a) (c+b) s f i :=
  let ⟨_,h,q⟩ := p
  ⟨_,add_le_add le_rfl h,q.carry c⟩

theorem up (p : r.Can a b s f i) (h : a ≤ c) : r.Can c b s f i := by
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  rw [add_comm]
  obtain ⟨e,g,q⟩ := p.carry d
  exact ⟨_,le_add_self.trans g,q⟩

theorem down (p : r.Can a b s f i) (h : c ≤ b) : r.Can a c s f i :=
  let ⟨_,g,q⟩ := p
  ⟨_,h.trans g,q⟩

theorem nil : r.Can a a 0 0 0 := Route.can .nil

theorem trans (p : r.Can a b s f i) (q : r.Can b c s' f' i') :
    r.Can a c (s+s') (f+f') (i+i') :=
  let ⟨_,h,p'⟩ := p
  let ⟨_,g,q'⟩ := q.up h
  ⟨_,g,p'.trans q'⟩

/-- Repeatedly use c as catalyst. -/
theorem repeat_catalyst (p : r.Can (c+a) (c+b) s f i) (k : ℕ) :
    r.Can (c+k•a) (c+k•b) (k*s) (k*f) (k*i) := by
  induction k with
  | zero => simp only [zero_smul,zero_mul]; exact nil
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    rw [show c + (k•a + a) = a + (c + k•a) by ac_rfl]
    refine (ih.carry a).trans ?_
    rw [show a + (c+k•b) = k•b + (c+a) by ac_rfl,
        show c + (k•b + b) = k•b + (c+b) by ac_rfl]
    exact p.carry _

theorem slow (a : P.Cargo) :
    r.Can (a + stride P • r.load false) (a + stride P • r.unload false) 1 0 0 := by
  simpa using (Route.step (r := r) false 1 (by decide) (fun _ => rfl) a .nil).can

theorem fast {q : ℕ} (hq : 0 < q) (a : P.Cargo) :
    r.Can (a + q • stride P • r.load true) (a + q • stride P • r.unload true) 0 q 1 := by
  simpa [mul_smul] using
    (Route.step (r := r) true q hq (by simp) a .nil).can

end Can

theorem Route.vol (p : r.Route a b s f i) :
    volume b = volume a := by
  induction p with
  | nil => rfl
  | step _ _ _ _ _ _ ih => rw [← ih,map_add,map_add,map_nsmul,map_nsmul,r.unload_eq]

theorem Route.on (p : r.Route a b s f i) (h : B.On a) : B.On b := by
  induction p with
  | nil => exact h
  | step _ _ _ _ _ _ ih =>
    exact (ih.sub le_self_add).add ((r.unload_on _).copies _)

theorem Route.card (p : r.Route a b s f i) :
    b.card ≤ a.card + (s+f) * stride P * P.s.T^2 := by
  induction p with
  | nil => simp
  | step fast k pos slow _ _ ih =>
    rw [Multiset.card_add] at ih ⊢
    rw [Multiset.card_nsmul]
    cases fast
    · rw [slow rfl]; simp
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ qi3 _
       let q2 := stride P
       let q3 := Multiset.card (unload r false)
       let q4 := Scale.T P.s ^ 2
       let q5 := Multiset.card a + (qi1 + 1 + qi2) * q2 * q4
       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
       have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q7
       let q9 := Multiset.card ((k * q2) • load r false)
       let q10 : ℝ := Nat.cast q9
       let q11 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
       let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
       have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) q8 (@RankCircuits.Cash.Proof.azr ℝ q6 q12)
       have q14 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 q9)
       have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (Multiset.card a))
       have q16 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 ((qi1 + qi2) * q2) q4
       have q17 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (qi1 + qi2) q2
       have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast q2)
       let q19 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
       have q20 := RankCircuits.Cash.Proof.preL (Nat.cast qi2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q19)
       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
       have q22 := RankCircuits.Cash.Proof.preL (Nat.cast qi1) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q19)
       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
       let q24 := RankCircuits.Cash.Proof.pre (Nat.cast qi2) 1 q19
       let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
       let q26 := RankCircuits.Cash.Proof.pre (Nat.cast qi1) 1 q19
       let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
       have q28 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@RankCircuits.Cash.Proof.ajs ℝ q6 q25 q27)
       have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ qi1 qi2) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) q18 q28
       have q30 := @RankCircuits.Cash.Rules.castNatPow ℝ q6 (Scale.T P.s) 2
       have q31 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
       let q32 : ℝ := Nat.cast (Scale.T P.s)
       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q32 _ _ _ 1 1 q31) rfl
       have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q33
       have q35 := @RankCircuits.Cash.Proof.preR ℝ _ q32 q26 RankCircuits.Cash.Proof.eps q26 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q26)
       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
       have q37 := @RankCircuits.Cash.Proof.preR ℝ _ q32 q24 RankCircuits.Cash.Proof.eps q24 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q24)
       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
       let q39 := RankCircuits.Cash.Proof.pre q32 2 q26
       let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
       let q41 := RankCircuits.Cash.Proof.pre q32 2 q24
       let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
       have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q38 (@RankCircuits.Cash.Proof.aj ℝ q6 q40 q42)
       have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q17 q29) (Eq.trans q30 q34) q43
       have q45 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans q16 q44) (@RankCircuits.Cash.Proof.right0 ℝ _ q40 q42 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q40) (@RankCircuits.Cash.Proof.aj ℝ _ _ q42))
       have q46 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q45
       have q47 := @RankCircuits.Cash.Rules.castNatAdd ℝ q6 (Multiset.card qi3) q9
       have q48 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (Multiset.card qi3))
       have q49 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q12)
       have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q51 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card qi3)) 1 RankCircuits.Cash.Proof.eps
       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
       let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
       let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51
       have q56 := @RankCircuits.Cash.Proof.both ℝ _ q12 q53 q54 q55 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q50 q52 q7
       have q57 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q47 q49) q56
       have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q46 q57 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q42 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q40 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ q40 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q42))
       have q59 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card qi3 + q9) (Multiset.card a + (qi1 + qi2) * q2 * q4) ih
       let q60 : ℝ := Nat.cast q3
       let q61 := RankCircuits.Cash.Proof.pre q60 1 RankCircuits.Cash.Proof.eps
       have q62 := RankCircuits.Cash.Proof.preL (Nat.cast q2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q61)
       have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
       have q64 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q60) q63
       have q65 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q6 q2 q3) q64
       have q66 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q48 q65 (@RankCircuits.Cash.Proof.aj ℝ _ q53 _)
       have q67 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q66
       have q68 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (qi1 + 1 + qi2) q2
       have q69 := @RankCircuits.Cash.Rules.castNatAdd ℝ q6 (qi1 + 1) qi2
       have q70 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast qi2)
       have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ qi1 _) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
         (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) q70 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q19) rfl
       have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q72 q21 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q25)
       have q74 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q25 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) q27
       have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q23 q74
       have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q69 q71) q18 q75
       have q77 := RankCircuits.Cash.Proof.preR q32 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q19)
       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
       let q79 := RankCircuits.Cash.Proof.pre q32 2 q19
       let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
       have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q78 (@RankCircuits.Cash.Proof.aj ℝ q6 q42 q80)
       have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q36 q81 (@RankCircuits.Cash.Proof.aj ℝ _ q40 _)
       have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q68 q76) (Eq.trans q30 q34) q82
       have q84 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ _ q4) q83
       have q85 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q15 q84 (@RankCircuits.Cash.Proof.right0 ℝ _ q40 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q40) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q86 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q85
       have q87 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q86 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q40 _ _ _ _
         (@RankCircuits.Cash.Proof.ajs ℝ _ q40 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card a)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q91 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ q39) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q89 q90 q7
       have q92 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q91 q88 q7
       have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79
       have q96 := @RankCircuits.Cash.Proof.both ℝ _ q42 q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41) q95 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q93 q94 q7
       have q97 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q96 q7
       have q98 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q87 q97
       have q99 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q67 q98 (@RankCircuits.Cash.Proof.both ℝ _ q53 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q53 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q53 _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q95 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q95) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q101 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54
       have q102 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q103 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q90 q102
       have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q105 := @RankCircuits.Cash.Proof.left1 ℝ _ q54 q55 q53 RankCircuits.Cash.Proof.z q54 q104 (@RankCircuits.Cash.Proof.azr ℝ q6 q54)
       have q106 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card a)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q54 q55)
         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card a)) 1 RankCircuits.Cash.Proof.eps)) q53 RankCircuits.Cash.Proof.z q54 q54 q88 q105 (@RankCircuits.Cash.Proof.azl ℝ q6 q54)
       have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q106 q101
       let q108 := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 q61
       let q109 := RankCircuits.Cash.Proof.node q95 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108)
       have q110 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.azl ℝ q6 q109)
       have q111 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54) q109
       have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q107 q110 q111
       have q114 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q4 (@unload_card P B r false)
       have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
       have q117 := @RankCircuits.Cash.Proof.normNeg ℝ _ q60 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61) q116 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q60) q115
       have q118 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q32 2 RankCircuits.Cash.Proof.eps)) q116
       have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q30 q34) q117 q118
       have q120 := RankCircuits.Cash.Proof.certify _ _ _ _ q119 q114
       have q121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q18 q8 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q6 q2)
       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
       have q123 := @RankCircuits.Cash.Proof.aj ℝ q6 q80 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
       have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q78 q122 q123
       have q125 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q121 q120 q124
       have q127 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q50 q102
       have q129 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
       have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q132 := fun (q1 : ¬Multiset.card qi3 + q2 * q3 ≤ q5) => have q100 := (RankCircuits.Cash.Proof.certify _ _ _ _ q99 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ q5 _ (@Eq.refl Bool true)
         (@RankCircuits.Cash.Proof.negLE ℕ _ _ q5 q1)) :); have q113 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q58 q59) q100 q112 :);
         have q126 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 q125 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q109 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q95 _ q80 _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q79 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q108 _ _ (@Eq.refl Bool true)) q7) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
         have q128 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 q126 q127 :); have q131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q128 q129 q130 :);
         (RankCircuits.Cash.Proof.hfalse q131 :)
       exact Classical.byContradiction q132)
    · simp
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ qi3 _
       let q2 := stride P
       let q3 := Multiset.card (unload r true)
       let q4 := Scale.T P.s ^ 2
       let q5 := Multiset.card a + (qi1 + (qi2 + k)) * q2 * q4
       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q7 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
       have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q7
       let q9 := Multiset.card ((k * q2) • load r true)
       let q10 : ℝ := Nat.cast q9
       let q11 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
       let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
       have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) q8 (@RankCircuits.Cash.Proof.azr ℝ q6 q12)
       have q14 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 q9)
       have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (Multiset.card a))
       have q16 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 ((qi1 + qi2) * q2) q4
       have q17 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (qi1 + qi2) q2
       have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast q2)
       let q19 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
       have q20 := RankCircuits.Cash.Proof.preL (Nat.cast qi2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q19)
       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
       have q22 := RankCircuits.Cash.Proof.preL (Nat.cast qi1) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q19)
       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
       let q24 := RankCircuits.Cash.Proof.pre (Nat.cast qi2) 1 q19
       let q25 := RankCircuits.Cash.Proof.pre (Nat.cast qi1) 1 q19
       have q26 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
       have q27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q23 q26
       have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ qi1 qi2) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))) q18 q27
       have q29 := @RankCircuits.Cash.Rules.castNatPow ℝ q6 (Scale.T P.s) 2
       have q30 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
       let q31 : ℝ := Nat.cast (Scale.T P.s)
       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q31 _ _ _ 1 1 q30) rfl
       have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q32
       have q34 := @RankCircuits.Cash.Proof.preR ℝ _ q31 q24 RankCircuits.Cash.Proof.eps q24 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q24)
       have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
       have q36 := @RankCircuits.Cash.Proof.preR ℝ _ q31 q25 RankCircuits.Cash.Proof.eps q25 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q25)
       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
       let q38 := RankCircuits.Cash.Proof.pre q31 2 q24
       let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
       let q40 := RankCircuits.Cash.Proof.pre q31 2 q25
       let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
       have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q37 (@RankCircuits.Cash.Proof.aj ℝ q6 q39 q41)
       have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q17 q28) (Eq.trans q29 q33) q42
       have q44 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans q16 q43) (@RankCircuits.Cash.Proof.right0 ℝ _ q39 q41 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q39) (@RankCircuits.Cash.Proof.aj ℝ _ _ q41))
       have q45 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q44
       have q46 := @RankCircuits.Cash.Rules.castNatAdd ℝ q6 (Multiset.card qi3) q9
       have q47 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (Multiset.card qi3))
       have q48 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q10) (@RankCircuits.Cash.Proof.aj ℝ _ _ q12)
       let q49 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card qi3)) 1 RankCircuits.Cash.Proof.eps
       have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
       let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
       let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
       have q55 := @RankCircuits.Cash.Proof.both ℝ _ q52 q12 q53 q54 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q50 q51 q7
       have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q46 q48) q55
       have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q45 q56 (@RankCircuits.Cash.Proof.both ℝ _ _ q41 q53 q54 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q39 _ q53 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q39 q53)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q41 q54) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q58 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card qi3 + q9) (Multiset.card a + (qi1 + qi2) * q2 * q4) ih
       have q59 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (k * q2) q3
       have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast k)
       have q61 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q19)
       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
       have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q60 q18 q62
       have q64 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q6 k q2) q63
       let q65 : ℝ := Nat.cast q3
       let q66 := RankCircuits.Cash.Proof.pre q65 1 RankCircuits.Cash.Proof.eps
       have q67 := RankCircuits.Cash.Proof.preL (Nat.cast q2) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q66)
       have q68 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q67
       have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
       have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q65) q69
       have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q47 (Eq.trans q59 q70) (@RankCircuits.Cash.Proof.aj ℝ _ q52 _)
       have q72 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q71
       have q73 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 ((qi1 + (qi2 + k)) * q2) q4
       have q74 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (qi1 + (qi2 + k)) q2
       have q75 := @RankCircuits.Cash.Rules.castNatAdd ℝ q6 qi1 (qi2 + k)
       have q76 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast qi1)
       have q77 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q76 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ qi2 k) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q60
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q75 q77) q18 (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q23 q62 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       let q79 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q19
       have q80 := RankCircuits.Cash.Proof.preR q31 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q79)
       have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
       let q82 := RankCircuits.Cash.Proof.pre q31 2 q79
       let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
       have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q37 (@RankCircuits.Cash.Proof.aj ℝ q6 q83 q41)
       have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q84 (@RankCircuits.Cash.Proof.aj ℝ _ q39 _)
       have q86 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q74 q78) (Eq.trans q29 q33) q85
       have q87 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q15 (Eq.trans q73 q86) (@RankCircuits.Cash.Proof.right0 ℝ _ q39 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q39) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q88 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q87
       have q89 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q88 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q39 _ _ _ _
         (@RankCircuits.Cash.Proof.ajs ℝ _ q39 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       let q90 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card a)) 1 RankCircuits.Cash.Proof.eps
       have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
       have q95 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q39 (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q92 q93 q7
       have q96 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q95 q91 q7
       have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40
       have q100 := @RankCircuits.Cash.Proof.both ℝ _ q83 q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q99 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q97 q98 q7
       have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q96 q100 q7
       have q102 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q89 q101
       have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q72 q102 (@RankCircuits.Cash.Proof.both ℝ _ q52 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q52 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q52 _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q99 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q99) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q105 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q6) q7
       have q106 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
       have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q60 q105 q106
       have q108 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge 0 k (Nat.zero_le k)
       have q109 := RankCircuits.Cash.Proof.certify _ _ _ _ q107 q108
       have q110 := RankCircuits.Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q19)
       have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
       have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q18 q8 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q6 q2)
       have q113 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q112 q109 q111
       have q114 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q4 (@unload_card P B r true)
       have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
       have q117 := @RankCircuits.Cash.Proof.normNeg ℝ _ q65 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66) q116 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q65) q115
       have q118 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q31 2 RankCircuits.Cash.Proof.eps)) q116
       have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q29 q33) q117 q118
       have q120 := RankCircuits.Cash.Proof.certify _ _ _ _ q119 q114
       have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q68 rfl
       let q122 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 q66)
       let q123 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122
       have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q81 q121 (@RankCircuits.Cash.Proof.aj ℝ q6 q83 q123)
       have q125 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q113 q120 q124
       have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q128 := @RankCircuits.Cash.Proof.left1 ℝ _ q99 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q123 RankCircuits.Cash.Proof.z q99 q127 (@RankCircuits.Cash.Proof.azr ℝ q6 q99)
       have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q128 (@RankCircuits.Cash.Proof.azl ℝ q6 q99)
       let q130 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q94) q52) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
       have q131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.aj ℝ q6 q130 q99)
       have q133 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q134 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q93 q133
       have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q135 q133
       have q137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q91 q133
       have q138 := @RankCircuits.Cash.Proof.left1 ℝ _ q54 q41 q99 RankCircuits.Cash.Proof.z q54 q98 (@RankCircuits.Cash.Proof.azr ℝ q6 q54)
       have q139 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54
       have q140 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q39 q53) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)) (RankCircuits.Cash.Proof.node q54 q41) q130 q99
         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q54) q137 q138 q139
       have q142 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q51 q133
       have q144 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
       have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q147 := fun (q1 : ¬Multiset.card qi3 + k * q2 * q3 ≤ q5) => have q104 := (RankCircuits.Cash.Proof.certify _ _ _ _ q103 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ q5 _ (@Eq.refl Bool true)
         (@RankCircuits.Cash.Proof.negLE ℕ _ _ q5 q1)) :); have q132 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q104 q125 q131 :);
         have q141 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q57 q58) q132 q140 :);
         have q143 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 q141 q142 :); have q146 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q143 q144 q145 :);
         (RankCircuits.Cash.Proof.hfalse q146 :)
       exact Classical.byContradiction q147)

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
