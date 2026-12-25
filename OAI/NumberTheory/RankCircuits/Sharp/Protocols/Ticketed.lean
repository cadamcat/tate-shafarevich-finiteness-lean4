-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Swap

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

variable [Laws P]
variable {x : Desk P α} {y : Desk P β} {p : β → α} {loss : ℝ}

/-- Sufficient for a signal to have full entropy. -/
theorem full_signal {X : α → A}
    (test : ∀ z : Desk P α, x.Carries id z id → z.Vanish X → z.e = 0) :
    x.H X = x.e := by
  let r := x.reveal X
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.H x X)) q5
   have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.e x)) q6 q7
   have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (Desk.H x X) (Desk.e x)) => @Cash.Proof.certify _ q3 _ _ _ _ q8 q2
   have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.e x)) q11
   have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps))
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.H x X)) q12 q13
   have q15 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt (Desk.e x) (Desk.H x X)) => Cash.Proof.certify _ _ _ _ q14 q10
   have q17 := @Kernel.carry _ _ qi2 _ _ _ _ _ _ _ _ (@Reveal.kernel _ _ qi2 S P α A x X r)
   have q18 := @Kernel.vanish _ _ qi2 _ _ _ _ _ _ _ _ (@Reveal.kernel _ _ qi2 S P α A x X r)
   have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Desk.e r.k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Desk.e r.k)) q19
   have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.e r.k) 1 Cash.Proof.eps))
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 (test _ q17 q18)
   have q24 := @Kernel.e _ _ qi2 _ _ _ _ _ _ _ _ (@Reveal.kernel _ _ qi2 S P α A x X r)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q8 q20 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q24
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
   have q27 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Desk.e r.k) 1 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q28 q30 (@Cash.Proof.aj ℝ _ _ _)
   have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.e r.k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
   have q33 := Cash.Proof.heqMul _ _ _ q25 (Cash.Proof.mulL _ _ _ _ _ _ q31 q26 q32)
   have q35 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Desk.e r.k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4))) => have q34 := (Cash.Proof.hadd _ _ _ _ _ q33 q16
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) q5 (@Cash.Proof.azr ℝ _ _)) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q34 q35 :);
     (Cash.Proof.hfalse q36 :)
   have q41 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4))) => have q39 := (Cash.Proof.hadd _ _ _ _ _ q25 q38
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q11 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.heqMul ℝ _ _ _ _ q23 q28) q39 q19 :); (Cash.Proof.hfalse q40 :)
   have q43 := fun (q1 : ¬Desk.H x X = Desk.e x) => Or.elim (Or.imp q9 q15 (Cash.Proof.neCases _ _ _ q1)) q37 q41
   exact Classical.byContradiction q43)

theorem upgrade_holds (h : Encoder.Upgrade x y p loss) : Holds x y p :=
  .of_dom h.carry h.dom

variable {I V : Type}

/-- Assemble a rig after a gate. -/
abbrev equip (h : Encoder.Upgrade x y p loss) (Y : β → A)
    {mail : α → B} {ticket : Ticket F α} {postage : ℝ}
    (r : Refundable P mail ticket postage)
    (sensor : I → α → V)
    (inj : Function.Injective fun a => (mail a,fun i => sensor i a)) :
    Rig P A I V where
  β := β
  y := y
  Y := Y
  M := B
  mail := mail ∘ p
  ticket := prior ticket p
  postage := postage
  sensor i := sensor i ∘ p
  refundable := r.comp p
  clears z f carry m s := by
    apply h.clear z f carry
    have k : z.Vanish (fun b i => sensor i (p (f b))) := Desk.vanish_pi s
    exact (m.prod k).entails (fun _ _ e => inj e)


/-- Cold budget via an auxiliary family of readings. -/
theorem cold_cap [Fintype I] {D : ℝ} (hd : 0 ≤ D) {d : I → ℝ} (h : ∀ i, 0 ≤ d i)
    {u M : ℝ} (pos : 0 ≤ u)
    {mail : α → B} (m : u * x.H mail ≤ M)
    {v : I → ℝ} {X : I → α → V} (c : ∀ i, u * x.H (X i) ≤ v i)
    {t : Exact α}
    (e : t ≤ Test.exact D mail + ∑ i, Test.exact (d i) (X i)) :
    u * cold x t ≤ D * M + ∑ i, d i * v i := by
  have i := cold_add x 0 hd mail
  rw [zero_add,cold_zero,zero_add] at i
  refine (mul_le_mul_of_nonneg_left ((cold_mono x e).trans
    ((cold_sum _ _ _ h _).trans (add_le_add i le_rfl))) pos).trans ?_
  rw [mul_add,mul_left_comm, Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left m hd) (Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c i) (h i))

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
