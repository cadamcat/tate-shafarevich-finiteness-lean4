-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.High
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Base

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

/-- Guarded representative, center zero. -/
structure Guarded (W : World S v α) (z : Sig S L α) (x : W.A 0)
    (s : Gates C) : Prop where
  eval : W.Eval 0 z
  val : W.val 0 z = x
  guard : W.Guard z s
  away : Away s

namespace Guarded
variable {W : World S v α} {z : Sig S L α} {x : W.A 0} {s : Gates C}

/-- Guard lets us convert semantic valuation into free literal tap by
`Guard.improve`. -/
lemma free (h : Guarded W z x s) {a : ℝ} (ha : High a x) :
    W.Tap z (rod (S.core 0) a) := by
  have tap := h.eval.weak (h.val ▸ ha)
  rw [←site_core C] at tap
  simpa only [World.Tap,MeasureTheory.integral_zero] using h.guard.improve h.eval tap tap a
    (.inl h.away) (fun _ => 0) (MeasureTheory.integrable_zero ..)
    (fun _ => le_rfl) (by simp)

lemma buy (h : Guarded W z x s) {a : ℝ} (an : 0 ≤ a) (hi : High 0 x)
    {U} (w : C.Window U) (sub : region s ⊆ U) :
    W.Can (a*C.mass U) (Lit z (rod (S.core 0) a)) := by
  have tap := h.eval.weak (h.val ▸ hi)
  rw [←site_core C] at tap
  obtain ⟨i,e⟩ := charge_info w a 0
  simp only [fee,mul_zero,add_zero] at e
  rw [mul_comm,←e]
  exact h.guard.improve h.eval tap tap a (.inl h.away) _ i (charge_nn (by simp [an]))
    (fun k hk => by simp [charge,indicator_of_mem (sub hk)])

end Guarded

namespace Theater

variable (T : Theater S v α)

/-- Signal in model algebra depending on log. -/
abbrev Voice := (u : Log S L α) → (T.showAt u).A 0

variable (base : Log S L α)

/-- Thus with a fixed guarded representative, targeting a voice's
valuation is equivalent to a literal tap. -/
lemma cmd_guarded {z : Sig S L α} {x : T.Voice} (o : Own base.1 z)
    {s : Gates C} (g : ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s) (a : ℝ) :
    T.Cmd base (fun u => High a (x u)) (rodTap z a) where
  footprint := by rwa [rodTap,used_single,Extra.vars]
  mono _ := T.E.mono_tap T.good _ _
  achieve u hu h := by
    have tap := World.tap_mem (W := T.showAt u)
      (Multiset.mem_of_le h (Multiset.mem_singleton_self _))
    rw [←(g u hu).val]
    exact tap.norm_le
  install t ht high := by
    simpa [cost,showAt,rodTap] using ((g t ht).free (high t le_rfl)).can.install_tap
      (Subset.trans o base.2)

/-- Depth knob equipped with guarded signal. -/
def Dial (U : Set C.M) (x : T.Voice) :=
  ∃ (z : Sig S L α) (s : Gates C), Own base.1 z ∧ region s ⊆ U ∧
    ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s

variable {T base} {x : T.Voice} {U : Set C.M}

/-- Dial enables midpoint mixing of thresholds. -/
lemma Dial.trio (d : T.Dial base U x) (a b c : ℝ) (eq : c = (a+b)/2) :
    T.Trio base (fun u => High a (x u)) (fun u => High b (x u)) (fun u => High c (x u)) := by
  obtain ⟨z,s,o,-,g⟩ := d
  refine ⟨_,_,_,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,?_⟩
  have e : c = (1-1/2)*a+1/2*b := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := (1 - 1 / 2) * a + 1 / 2 * b
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                      let q7 := Cash.Proof.pre a 1 Cash.Proof.eps
                                      let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                      let q9 := Cash.Proof.pre b 1 Cash.Proof.eps
                                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                      have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normAtom ℝ q4 b) (@Cash.Proof.ajs ℝ q4 q8 q10)
                                      have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      let q14 := Cash.Proof.leaf ⟨1, 0, 1⟩ q9
                                      let q15 := Cash.Proof.leaf ⟨1, 0, 1⟩ q7
                                      have q16 := Cash.Proof.mulL _ _ _ _ _ _ q12 q13 (@Cash.Proof.aj ℝ q4 q14 q15)
                                      have q17 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (a + b) 2) (Cash.Proof.normMul _ _ _ _ _ q11 q6 q16)
                                      let q18 := Cash.Proof.pre c 1 Cash.Proof.eps
                                      have q19 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q19
                                      have q21 := Cash.Proof.normSub _ _ _ _ _ q17 q20 (@Cash.Proof.aj ℝ _ _ _)
                                      have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 eq
                                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q6 q24
                                      have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q27 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q25) q26
                                      have q28 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                      have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q27 q28
                                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                                      have q31 := Cash.Proof.normMul _ _ _ _ _ q29 (@Cash.Proof.normAtom ℝ q4 a) q30
                                      have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 q9) rfl
                                      have q33 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q25) (@Cash.Proof.normAtom ℝ q4 b) q32
                                      have q34 := Cash.Proof.normAdd _ _ _ _ _ q31 q33 (@Cash.Proof.ajs ℝ q4 q15 q14)
                                      have q35 := Cash.Proof.normSub _ _ _ _ _ q34 q20 (@Cash.Proof.aj ℝ _ _ _)
                                      have q36 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt c q3) => Cash.Proof.certify _ _ _ _ q35 q23
                                      have q38 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q39 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                      let q42 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q9) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
                                      have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) (Cash.Proof.normNeg _ _ _ q34 q40) (@Cash.Proof.ajs ℝ q4 q41 q42)
                                      have q44 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 c) => Cash.Proof.certify _ _ _ _ q43 q37
                                      let q46 := Cash.Proof.node q14 q15
                                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                      have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ q4 q10 q8)
                                      have q51 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q10 q8) (Cash.Proof.leaf ⟨0, 2, 0⟩ q18)
                                      have q52 := Cash.Proof.heqMul _ _ _ q22 (Cash.Proof.mulL _ _ _ _ _ _ q50 q47 q51)
                                      have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                      have q54 := @Cash.Proof.aj ℝ q4 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                      have q55 := Cash.Proof.heqMul _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q16 q53 q54)
                                      have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                      have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                      have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q9) (Cash.Proof.leaf ⟨0, 1, 1⟩ q7)
                                      have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q18) rfl
                                      have q60 := @Cash.Proof.mulL ℝ _ q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q42 q41 (Cash.Proof.node q42 q41) (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58) q59
                                        (@Cash.Proof.aj ℝ q4 q42 q41)
                                      have q61 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q62 := Cash.Proof.both _ _ _ _ _ _ _ q40 q61 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q64 := fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18))) => have q63 := (Cash.Proof.hadd _ _ _ _ _ q45 (Cash.Proof.heqMul _ _ _ q55 q60) q62 :);
                                        (Cash.Proof.hfalse q63 :)
                                      have q67 := fun (q1 : ¬c = q3) => have q65 := (Or.resolve_left (Or.imp q36 q44 (Cash.Proof.neCases _ _ _ q1)) q64 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q65 q62) :)
                                      exact Classical.byContradiction q67)
  rw [e]
  simpa only [mul_zero,add_zero] using!
    (Mix.tap (z := z) (x := 0) (y := 0) (u := 1/2) (a := a) (b := b))

/-- Turn up dial from zero at cost proportional to window mass. -/
lemma Reach.buy {b} {P} (h : T.Reach base b P) (d : T.Dial base U x)
    (w : C.Window U) (unit : ∀ u, base ≤ u → High 0 (x u)) {a : ℝ} (an : 0 ≤ a) :
    T.Reach base (b + a*C.mass U) (fun u => P u ∧ High a (x u)) := by
  obtain ⟨z,s,o,sub,g⟩ := d
  have cmd := T.cmd_guarded _ o g a
  obtain ⟨t,l,k,paid,done⟩ := h
  refine ⟨_,?_,k.plus cmd.physical cmd.mono,?_,?_⟩
  · exact l.trans (le_self_add : t.1 ≤ _)

  · rw [EReal.coe_add]
    exact (((g t l).buy an (unit t l) w sub).install_tap (Subset.trans o base.2)).trans
      (add_le_add paid le_rfl)
  · intro u le
    have lu : t ≤ u := (le_self_add : t.1 ≤ t.1 + rodTap z a).trans le
    exact ⟨done _ lu,cmd.achieve u (l.trans lu) (le_add_self.trans le)⟩

/-- Turn up many dials. -/
lemma Reach.drive [Fintype I] {b} {P} (h : T.Reach base b P)
    {U : I → Set C.M} {x : I → T.Voice} {a : I → ℝ}
    (d : ∀ i, T.Dial base (U i) (x i))
    (w : ∀ i, C.Window (U i)) (unit : ∀ i u, base ≤ u → High 0 (x i u))
    (an : ∀ i, 0 ≤ a i) :
    T.Reach base (b + ∑ i, a i*C.mass (U i)) (fun u => P u ∧ ∀ i, High (a i) (x i u)) := by
  suffices ∀ s : Finset I, T.Reach base (b + ∑ i ∈ s, a i*C.mass (U i))
      (fun u => P u ∧ ∀ i ∈ s, High (a i) (x i u)) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i _ _ ih =>
    rw [Finset.sum_cons,add_comm (_ * _),←add_assoc]
    refine (ih.buy (d i) (w i) (unit i) (an i)).map ?_ le_rfl
    exact fun _ _ e => ⟨e.1.1,by simp [e.2]; exact e.1.2⟩

end Theater
end OAI.NumberTheory.EllipticRank.Apex
