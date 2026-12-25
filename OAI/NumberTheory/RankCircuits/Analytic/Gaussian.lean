-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Certificate

/-! Proof of the Gaussian marker interface from the pressure API, given a degree-one place. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real NumberField DeskTheory DeskTheory.Coupon

variable {K F : Type} [Field K] [Field F]

lemma spread {I L M : Type} (ι : K →+* F) (v : FinPlace F)
    (ρ : 𝓞 K →+* ZMod v.1.val)
    (hr : ∀ x : 𝓞 K, ‖v.2 (ι x) - (ρ x).val‖ < 1)
    (s : I → Finset (L → 𝓞 K))
    (hs : ∀ i, HR.Balanced (fun x : s i ↦ HR.reads ρ x.val))
    (z : I → L → M → 𝓞 K) :
    Spread v (port (s := s) ι z) := by
  refine ⟨fun x p ↦ ρ (reading z p.1 p.2 x), fun p x ↦ hr (reading z p.1 p.2 x),
    HR.Balanced.card ?_⟩
  intro b
  choose e he using fun i ↦ hs i (fun l ↦ b (i,l))
  refine ⟨Equiv.prodCongr (Equiv.refl M) (Equiv.piCongrRight e), ?_⟩
  intro x
  funext ⟨i,l⟩
  change ρ (z i l x.1 + (e i (x.2 i)).val l) = ρ (z i l x.1 + (x.2 i).val l) + b (i,l)
  rw [map_add, map_add, add_assoc]
  exact congrArg (ρ (z i l x.1) + ·) (congrFun (he i (x.2 i)) l)

variable [NumberField F] {S : Scene}

theorem gaussian_of_place (P : Setup F S) [Sensors P]
    (v : FinPlace F) (r : 𝓞 F →+* ZMod v.1.val)
    (hr : ∀ x : 𝓞 F, ‖v.2 x - (r x).val‖ < 1) :
    Gaussian P := by
  constructor
  intro K _ _ ι
  let ρ := r.comp (RingOfIntegers.mapRingHom ι)
  refine ⟨2 * (HR.rad K + v.1.val), by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 _ _ qi2 qi3
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q3 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) v.fst.val
                                        have q8 := fun (q1 : ¬0 ≤ 2 * (HR.rad K + Nat.cast v.fst.val)) => have q4 : (0 : ℝ) ≤ (Nat.cast v.fst.val) := (q3 :); have q5 : ((2 * (HR.rad K + Nat.cast v.fst.val)) : ℝ) < 0 := ((not_le.mp q1) :);
                                          have q6 : (0 : ℝ) < (HR.rad K) := ((@HR.rad_pos _ _ qi3) :); (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + q6 : (0 : ℝ) < 0) :)
                                        exact Classical.byContradiction q8), ?_⟩
  intro I L _ _ b w g hb hg hsym hd hw
  choose s ha hs using fun i ↦ HR.exists_alphabet ρ (w i) (g i) (hg i) (hd i) (fun σ ↦ by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ qi2 qi3 _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q7 := fun (q1 : ¬2 * (HR.rad K + Nat.cast v.fst.val) ≤ rexp (w i - g i σ)) => have q3 : ((w i - g i σ + 1) : ℝ) ≤ (rexp (w i - g i σ)) := ((add_one_le_exp (w i - g i σ)) :);
       have q4 : ((rexp (w i - g i σ)) : ℝ) < (2 * (HR.rad K + Nat.cast v.fst.val)) := ((not_le.mp q1) :); have q5 : ((2 * (HR.rad K + Nat.cast v.fst.val) + g i σ) : ℝ) ≤ (w i) := ((hw i σ) :);
       (lt_irrefl _ (by linear_combination q3 + q4 + q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7))
  refine ⟨s, ha, ?_⟩
  intro M _ _ z
  have ne (i) : Nonempty ↥(s i) := (ha i).nonempty.to_subtype
  have hp := v.1.property.two_le
  have spread' := spread ι v ρ (fun x ↦ hr (RingOfIntegers.mapRingHom ι x)) s hs z
  obtain ⟨x,hx⟩ := Sensors.marker (P := P) v (fun p ↦ b p.1) _
    (fun p ↦ by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 _ _ _ _ _ _ _ _
                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                 have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (b p.1).a 1 Cash.Proof.eps)
                 have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q3 rfl
                 have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 ((b p.1).a)) q4
                 have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (b p.1).b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((b p.1).b)) q6
                 have q8 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (b p.1).a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b p.1).b 1 Cash.Proof.eps))
                 have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q2 _ _ _ _ _ q5 q7 q8) (hb p.1)
                 have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((b p.1).a)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                   (@Cash.Proof.azr ℝ _ _)) (Band.pos (b p.1))
                 have q11 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 v.fst.val hp
                 have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q12
                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast v.fst.val)) q13 (@Cash.Proof.ajs ℝ _ _ _)
                 have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                 have q16 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps)
                 have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q16 rfl
                 have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                 have q19 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify _ _ _ _ q14 q11) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q18
                 have q20 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (b p.1).a 1 Cash.Proof.eps)
                 have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                 have q22 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps)
                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL ((b p.1).a) _ _ _ 1 q22) rfl
                 have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b p.1).a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (b p.1).a 1 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps)))
                 have q25 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q10 q19 (Cash.Proof.mulR _ _ _ _ _ _ q21 q23 q24)
                 have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q20 rfl
                 have q27 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (b p.1).a 1 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps))
                 have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
                 have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b p.1).a 1 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (b p.1).a 1 Cash.Proof.eps))
                 have q30 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q25 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q28 q26 q29)
                 have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ((b p.1).a) _ _ _ 1 q22) rfl
                 have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((b p.1).a)) (@Cash.Proof.normAtom ℝ q2 (Nat.cast v.fst.val)) q31
                 have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (b p.1).a 1 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q34 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b p.1).b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b p.1).a 1 (Cash.Proof.pre (Nat.cast v.fst.val) 1 Cash.Proof.eps)))
                 have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((b p.1).b)) (Cash.Proof.normNeg _ _ _ q32 q33) q34
                 have q39 := fun (q1 : ¬(b p.1).b ≤ (b p.1).a * Nat.cast v.fst.val) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                   have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q30 q36 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q33 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                   have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q37 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                   (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q38 :)
                 exact Classical.byContradiction q39)) spread'
  exact ⟨x, ok hx ha hg hsym⟩

end OAI.NumberTheory.RankCircuits.GScan
