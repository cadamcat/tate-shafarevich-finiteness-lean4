-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Caps
public import OAI.NumberTheory.RankCircuits.Tally

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Flow (Ctx Test)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S} {I α : Type} [Fintype I]

open scoped BigOperators
open Tally

/-- Potential at a rate s. -/
def pot (s : ℝ) (x : Desk P α) := x.ht - s * x.e

/-- Request at every place over p. -/
def req (P : Setup F S) (p : Nat.Primes) (s : ℝ) (hs : 0 ≤ s) : Flow.Request P.flow :=
  ⟨Finset.univ.map
      (⟨fun v : FinEmb F p => ⟨p,v⟩, fun _ _ e => sigma_mk_injective e⟩),
    fun _ => s, fun _ _ => hs⟩

lemma rebate (p : Nat.Primes) (s : ℝ) (hs : 0 ≤ s)
    (x : Desk P α) {A : Type} (f : α → A) :
    (req P p s hs).rebate x.ctx f =
      𝔼 v : FinEmb F p,
        (s * x.H f - x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f)) := by
  unfold Flow.Request.rebate req
  simp only [Finset.sum_map]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    div_eq_inv_mul, Finset.mul_sum]
  rfl

variable [Laws P]

lemma req_step {p : Nat.Primes} {s : ℝ} (hs : 0 ≤ s)
    {x y : Desk P α} {A : Type} {f : α → A} {r}
    (h : Kernel x f y r) :
    pot s y ≤ pot s x +
      𝔼 v : FinEmb F p, x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f) := by
  have g := h.ht (req P p s hs)
  rw [rebate, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
   have q3 := primeFact p
   have q4 := @Valued.isTopologicalDivisionRing (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
   have q5 := @Valued.completable (PadicAlgCl p.val) (AlgebraicClosure.instField ℚ_[p.val]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
   have q6 := @Valued.toIsUniformAddGroup (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
   have q7 := @PadicComplex.charZero _ q3
   let q8 := 𝔼 v, Ctx.Q (Desk.ctx x) (some ⟨p, v⟩) 0 (Test.exact s f)
   let q9 := pot s x + q8
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q11 := Cash.Proof.pre (Desk.e y) (nat_lit 1) Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normAtom ℝ q10 (Desk.e y)) q12
   let q14 := Cash.Proof.pre (Desk.H x f) (nat_lit 1) Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normAtom ℝ q10 (Desk.H x f)) q15
   let q17 := Cash.Proof.pre (Desk.e x) (nat_lit 1) Cash.Proof.eps
   let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
   have q19 := @Cash.Proof.aj ℝ q10 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q20 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Desk.e x)) q16 q19
   have q21 := @Cash.Proof.aj ℝ q10 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q22 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q23 := @Cash.Proof.normSub _ q10 _ _ _ _ _ q20 q13 (@Cash.Proof.left0 _ q10 _ _ _ _ _ q21 q22)
   have q24 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.eq _ _ _ q23 (@Kernel.e _ _ qi2 _ _ _ _ _ _ _ _ h)
   have q25 := @Cash.Proof.preR _ q10 s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q17)
   have q26 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := @Cash.Proof.preR _ q10 s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q11)
   have q28 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   let q29 := Cash.Proof.pre s (nat_lit 1) q17
   let q30 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q29
   let q31 := Cash.Proof.pre s (nat_lit 1) q11
   let q32 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q31
   have q33 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs ℝ q10 q30 q32)
   have q34 := @Cash.Proof.preR _ q10 s _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q14)
   have q35 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   let q36 := Cash.Proof.node q32 q30
   let q37 := Cash.Proof.pre s (nat_lit 1) q14
   let q38 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q37
   have q39 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ q10 q36 q38)
   have q40 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q37) rfl
   have q41 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q31) rfl
   have q42 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q29) rfl
   let q43 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q31
   let q44 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q29
   have q45 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ q10 q43 q44)
   let q46 := Cash.Proof.node q43 q44
   let q47 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q37
   have q48 := @Cash.Proof.mulL _ q10 _ _ _ _ _ _ q45 q40 (@Cash.Proof.aj ℝ q10 q46 q47)
   have q49 := @Cash.Proof.heqMul _ q10 _ _ _ (@Cash.Proof.heqMul _ q10 _ _ _ q24 q39) q48
   have q50 := @Cash.Proof.preL _ q10 s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q11)
   have q51 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := @Cash.Proof.normMul _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (Desk.e y)) q51
   have q53 := @Cash.Proof.cLeaf ℝ q10 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q54 := Cash.Proof.pre (Desk.ht y) (nat_lit 1) Cash.Proof.eps
   let q55 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q54
   have q56 := @Cash.Proof.normSub ℝ q10 (Desk.ht y) (s * Desk.e y) q55 q32 (Cash.Proof.node q32 q55) (@Cash.Proof.normAtom ℝ q10 (Desk.ht y)) (@Cash.Proof.normNeg _ q10 _ _ _ q52 q53) (@Cash.Proof.ajs ℝ q10 q55 q32)
   have q57 := @Cash.Proof.preL _ q10 s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q17)
   have q58 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := @Cash.Proof.normMul _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (Desk.e x)) q58
   have q60 := @Cash.Proof.cLeaf ℝ q10 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q61 := Cash.Proof.pre (Desk.ht x) (nat_lit 1) Cash.Proof.eps
   let q62 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q61
   have q63 := @Cash.Proof.normSub ℝ q10 (Desk.ht x) (s * Desk.e x) q62 q44 (Cash.Proof.node q44 q62) (@Cash.Proof.normAtom ℝ q10 (Desk.ht x)) (@Cash.Proof.normNeg _ q10 _ _ _ q59 q60) (@Cash.Proof.ajs ℝ q10 q62 q44)
   let q64 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
   let q65 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q64
   have q66 := @Cash.Proof.aj ℝ q10 q44 (Cash.Proof.node q62 q65)
   have q67 := @Cash.Proof.left1 _ q10 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q62 q65) q66
   have q68 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q63 (@Cash.Proof.normAtom ℝ q10 q8) q67
   have q69 := @Cash.Proof.cLeaf ℝ q10 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q10 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf ℝ q10 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q72 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q61
   let q73 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q64
   have q74 := @Cash.Proof.both ℝ q10 q62 q65 q72 q73 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q75 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q69 q74 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q76 := Cash.Proof.node q73 q55
   have q77 := @Cash.Proof.right1 _ q10 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q55 q73) (@Cash.Proof.aj ℝ q10 q72 q76)
   let q78 := Cash.Proof.node q72 q76
   have q79 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q32 q30) q77 (@Cash.Proof.aj ℝ q10 q36 q78)
   have q80 := @Cash.Proof.normSub _ q10 _ _ _ _ _ q56 (@Cash.Proof.normNeg _ q10 q9 _ _ q68 q75) q79
   have q82 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q83 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre r (nat_lit 1) Cash.Proof.eps)
   have q84 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 r) q82 (@Cash.Proof.azr ℝ q10 q83)
   have q85 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ q84 (@Kernel.nonneg _ _ qi2 _ _ _ _ _ _ _ _ h)
   have q86 := @Cash.Proof.preL _ q10 s _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q14)
   have q87 := @Cash.Proof.mLeaf _ q10 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := @Cash.Proof.normMul _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s) (@Cash.Proof.normAtom ℝ q10 (Desk.H x f)) q87
   have q89 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normAtom ℝ q10 q8) q71
   have q90 := @Cash.Proof.normSub ℝ q10 (s * Desk.H x f) q8 q47 q73 (Cash.Proof.node q47 q73) q88 q89 (@Cash.Proof.aj ℝ q10 q47 q73)
   have q91 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Desk.ht y)) (@Cash.Proof.normAtom ℝ q10 r) (@Cash.Proof.ajs ℝ q10 q55 q83)
   let q92 := Cash.Proof.node q47 q83
   have q93 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q83 q47) (@Cash.Proof.ajs ℝ q10 q55 q73) (@Cash.Proof.aj ℝ q10 q92 q76)
   have q94 := @Cash.Proof.cLeaf ℝ q10 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q97 := @Cash.Proof.cLeaf ℝ q10 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q10 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.both ℝ q10 q73 q55 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54) Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q100 := Cash.Proof.node q38 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre r (nat_lit 1) Cash.Proof.eps))
   let q101 := Cash.Proof.node q65 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q54)
   have q102 := @Cash.Proof.both ℝ q10 q92 q76 q100 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q99 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q103 := @Cash.Proof.normNeg _ q10 _ _ _ (@Cash.Proof.normAdd _ q10 _ _ _ _ _ q91 q90 q93) q102
   let q104 := Cash.Proof.node q62 q101
   have q105 := @Cash.Proof.right1 _ q10 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q62 q101) (@Cash.Proof.aj ℝ q10 q100 q104)
   have q106 := @Cash.Proof.normSub _ q10 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (Desk.ht x)) q103 q105
   have q107 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ q106 g
   have q108 := @Cash.Proof.right1 ℝ q10 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) q83 Cash.Proof.z q38 q95 (@Cash.Proof.azr ℝ q10 q38)
   have q109 := @Cash.Proof.right0 ℝ q10 q100 q104 q83 q38 (Cash.Proof.node q38 q104) q108 (@Cash.Proof.aj ℝ q10 q38 q104)
   have q110 := @Cash.Proof.cLeaf ℝ q10 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q110 q99 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q112 := @Cash.Proof.right1 ℝ q10 q38 q104 q78 Cash.Proof.z q38 q111 (@Cash.Proof.azr ℝ q10 q38)
   have q113 := @Cash.Proof.left1 ℝ q10 q36 q78 (Cash.Proof.node q38 q104) q38 (Cash.Proof.node q36 q38) q112 (@Cash.Proof.aj ℝ q10 q36 q38)
   have q115 := @Cash.Proof.both _ q10 _ _ _ _ _ _ _ q53 q69 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q116 := @Cash.Proof.both ℝ q10 q46 q47 q36 q38 Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q94 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q118 := fun (q1 : ¬pot s y ≤ q9) => have q81 := (@Cash.Proof.certify _ q10 Cash.Proof.Kind.gt _ _ _ q80 (Cash.Proof.negLE _ _ _ q1) :); have q114 := (@Cash.Proof.hadd _ q10 _ Cash.Proof.Kind.ge _ _ _ q81
     (@Cash.Proof.hadd _ q10 _ _ _ _ _ q85 q107 q109) q113 :); have q117 := (@Cash.Proof.hadd ℝ q10 Cash.Proof.Kind.eq Cash.Proof.Kind.gt (Cash.Proof.node q46 q47) (Cash.Proof.node q36 q38) Cash.Proof.z q49 q114 q116 :);
     (@Cash.Proof.hfalse _ q10 q117 :)
   exact Classical.byContradiction q118)

lemma H_pair {A B C : Type} (x : Desk P α)
    (f : α → A) (g : α → B) (h : α → C)
    (factor : ∀ a b, g a = g b → h a = h b → f a = f b) :
    x.H f ≤ x.H g + x.H h :=
  le_trans (x.ctx.ent_mono (fun _ _ e => factor _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2))
    (x.ctx.ent_pair_le _ _)

/-- Input for one prime: after carrying all symbols across, each lane
of residues can be bought at full rate minus gain per lane. -/
def Sale (x : Desk P α) (f : α → I → 𝓞 K) (s : ℝ) (k : ℕ)
    (p : Nat.Primes) (gain : FinEmb F p → ℝ) : Prop :=
  ∀ y, x.Carries id y id → ∀ (v : FinEmb F p) i,
    Local.AddBound y ⟨p,v⟩ k s (fun a => f a i)
      (s * (finrank ℚ K * k * log p.val) - gain v)

def radix (ps : Finset Nat.Primes) (k : ℕ) : ℕ := ∏ p ∈ ps, p.val^k

lemma radix_pos (ps : Finset Nat.Primes) (k : ℕ) : 0 < radix ps k :=
  Finset.prod_pos fun p _ => pow_pos p.property.pos _

lemma radix_coprime {ps : Finset Nat.Primes} {p} (h : p ∉ ps) (k : ℕ) :
    (p.val^k).Coprime (radix ps k) :=
  Nat.Coprime.prod_right fun q hq =>
    ((Nat.coprime_primes p.property q.property).mpr (fun e =>
      h ((Subtype.ext e : p = q) ▸ hq))).pow _ _

variable (x : Desk P α) (f : α → I → 𝓞 K) {s : ℝ} (hs : 0 ≤ s)
    (ps : Finset Nat.Primes) (k : ℕ)
    (gain : ∀ p, FinEmb F p → ℝ)
    (sale : ∀ p ∈ ps, Sale x f s k p (gain p))

include hs sale

lemma cuts_res :
    ∃ y, x.Carries id y id ∧ y.H (mods (radix ps k) f) ≤ 0 ∧
      pot s y ≤ pot s x + Fintype.card I *
        (s * (finrank ℚ K * log (radix ps k)) - ∑ p ∈ ps, 𝔼 v, gain p v) := by
  induction ps using Finset.induction_on with
  | empty =>
    refine ⟨x, .refl _ _, ?_, by simp [radix]⟩
    simp only [radix, Finset.prod_empty]
    exact (x.ctx.ent_mono (fun _ _ _ => Subsingleton.elim ..)).trans
      (x.ctx.ent_const ()).le
  | @insert p ps hp ih =>
    obtain ⟨y,carry,hm,hy⟩ := ih (fun q h => sale _ (Finset.mem_insert_of_mem h))
    obtain ⟨z,r,hz,_⟩ := Grading.reveal y (mods (p.val^k) f)
    rw [show radix (insert p ps) k = p.val^k * radix ps k from Finset.prod_insert hp]
    refine ⟨z, carry.trans hz.carry, ?_, ?_⟩
    · refine (H_pair z _ (mods (p.val^k) f) (mods (radix ps k) f)
        (fun a b h g => funext fun i =>
          mod_mul (radix_coprime hp k) (congrFun h i) (congrFun g i))).trans ?_
      rw [hz.trivial, zero_add]
      exact (hz.dom.comp (mods (radix ps k) f)).le_ent.trans hm
    · refine (req_step (p := p) hs hz).trans ?_
      have q : (𝔼 v : FinEmb F p, y.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s (mods (p.val^k) f))) ≤
          Fintype.card I * (s * (finrank ℚ K * k * log p.val) - 𝔼 v, gain p v) := by
        (suffices q0 : ∀ (i : FinEmb F p), @LE.le ℝ _ (Ctx.Q (Desk.ctx y) (some ⟨p, i⟩) 0 (Test.exact s (mods (p.val ^ k) f))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
           (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (Nat.cast (Fintype.card I)) (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (s * (Nat.cast
           (finrank ℚ K) * Nat.cast k * log (Nat.cast p.val))) (gain p i))) from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2 qi3 qi4 qi5 _ _ _
            have q1 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
            have q2 := primeFact p
            have q3 := @Valued.isTopologicalDivisionRing (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
            have q4 := @Valued.completable (PadicAlgCl p.val) (AlgebraicClosure.instField ℚ_[p.val]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
            have q5 := @Valued.toIsUniformAddGroup (PadicAlgCl p.val) ((AlgebraicClosure.instField ℚ_[p.val]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued p.val)
            have q6 := @PadicComplex.charZero _ q2
            have q7 := @Embeddings.instNonemptyRingHom _ _ _ _ q6 qi2 (@PadicComplex.isAlgClosed _ q2)
            have q8 := @instHasMemberUnivOfNonempty _ _ q7
            have q9 := @Sums.self ℝ instField (FinEmb F p) (Finset.expect Finset.univ) (expectSummator Finset.univ) (fun i => gain p i) True.intro
            have q10 := @display_std ℝ instField (FinEmb F p) (Finset.expect Finset.univ) (expectSummator Finset.univ)
            have q11 := @to_charZero _ _ qi4
            have q12 := @Display.probability _ _ _ _ _ _ q10 (s * (Nat.cast (finrank ℚ K) * Nat.cast k * log (Nat.cast p.val))) rfl
            have q13 := Sums.mul_left _ (Nat.cast (Fintype.card I)) (Sums.sub _ q12 q9)
            exact @Sums.pointwise _ _ _ _ _ _ false (expectLe Finset.univ) _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) q13 True.intro q0))
        exact fun v => grouped0 y ⟨p,v⟩ _ _ f _ (sale p (by simp) y carry v)
      rw [Finset.sum_insert hp, Nat.cast_mul, log_mul
        (by exact_mod_cast (pow_pos p.property.pos k).ne') (by exact_mod_cast (radix_pos ps k).ne'),
        Nat.cast_pow, log_pow]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 qqi2 qqi3 qqi4 qqi5 _ _ _
       have qq2 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
       let qq3 := p.val
       have qq4 := primeFact p
       have qq5 := @Valued.isTopologicalDivisionRing (PadicAlgCl qq3) ((AlgebraicClosure.instField ℚ_[qq3]).toDivisionRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qq3)
       have qq6 := @Valued.completable (PadicAlgCl qq3) (AlgebraicClosure.instField ℚ_[qq3]) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qq3)
       have qq7 := @Valued.toIsUniformAddGroup (PadicAlgCl qq3) ((AlgebraicClosure.instField ℚ_[qq3]).toDivisionRing.toRing) NNReal NNReal.instLinearOrderedCommGroupWithZero (PadicAlgCl.valued qq3)
       have qq8 := @PadicComplex.charZero _ qq4
       have qq9 := @RingOfIntegers.instFreeInt _ _ qqi4
       have qq10 := @to_charZero _ _ qqi4
       have qq14 := fun (qq1 : ¬pot s y + 𝔼 v, Ctx.Q (Desk.ctx y) (some ⟨p, v⟩) 0 (Test.exact s (mods (qq3 ^ k) f)) ≤ pot s x + Nat.cast (Fintype.card I) * (s * (Nat.cast (finrank ℚ K) * (Nat.cast k * log (Nat.cast qq3) + log (Nat.cast
         (radix ps k)))) - (𝔼 v, gain p v + ∑ x ∈ ps, 𝔼 v, gain x v))) => have qq11 : ((𝔼 v, Ctx.Q (Desk.ctx y) (some ⟨p, v⟩) 0 (Test.exact s (mods (qq3 ^ k) f))) : ℝ) ≤ (Nat.cast (Fintype.card I) * (s * (Nat.cast
                                                                            (finrank ℚ K) * Nat.cast k * log (Nat.cast qq3)) - 𝔼 v, gain p v)) := (q :);
         have qq12 : ((pot s x + Nat.cast (Fintype.card I) * (s * (Nat.cast (finrank ℚ K) * (Nat.cast k * log (Nat.cast qq3) + log (Nat.cast (radix ps k)))) - (𝔼 v, gain p v + ∑ x ∈ ps, 𝔼 v, gain x v))) : ℝ) < (pot s y + 𝔼 v, Ctx.Q
           (Desk.ctx y) (some ⟨p, v⟩) 0 (Test.exact s (mods (qq3 ^ k) f))) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq11 + qq12 + hy : (0 : ℝ) < 0) :)
       exact Classical.byContradiction qq14)

lemma cuts [Nonempty I] {B W : ℝ}
    (box : ∀ a i σ, |har σ (f a i)| ≤ B / 2)
    (wide : ∃ T, Safe K (radix ps k) T ∧ B + T ≤ exp W) :
    ∃ y, x.Carries id y id ∧ y.Vanish f ∧ y.H f = 0 ∧
      pot s y ≤ pot s x + Fintype.card I *
        (s * (finrank ℚ K * (W - rdLog K / 2)) - ∑ p ∈ ps, 𝔼 v, gain p v) := by
  have := x.finite
  have := x.nonempty
  obtain ⟨T,hT,hw⟩ := wide
  obtain ⟨y,carry,hm,hy⟩ := cuts_res x f hs ps k gain sale
  obtain ⟨z,r,hz,_⟩ := Grading.reveal y f
  refine ⟨z, carry.trans hz.carry, hz.vanish, hz.trivial, ?_⟩
  have he := (H_pair y f (mods (radix ps k) f) (highs (radix ps k) f) (fun _ _ => recover_many)).trans
    (add_le_add hm ((y.H_le _).trans (hT.box hw f box)))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _
   let q2 : ℝ := Nat.cast (Fintype.card I)
   have q3 := @to_charZero _ _ qi4
   let q4 : ℝ := Nat.cast (finrank ℚ K)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := @FloorSemiring.instCharZero ℝ semiring partialOrder FloorRing.toFloorSemiring
   let q7 := ∑ p ∈ ps, 𝔼 v, gain p v
   let q8 := pot s x + q2 * (s * (q4 * (W - rdLog K / 2)) - q7)
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre (Desk.e z) (nat_lit 1) Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := @Cash.Proof.normNeg _ q9 _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.e z)) q11
   let q13 := Cash.Proof.pre (Desk.H y f) (nat_lit 1) Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.normNeg _ q9 _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.H y f)) q14
   let q16 := Cash.Proof.pre (Desk.e y) (nat_lit 1) Cash.Proof.eps
   let q17 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13
   have q18 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q17
   have q19 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.e y)) q15 q18
   have q20 := @Cash.Proof.ajs ℝ q9 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q21 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
   have q22 := @Cash.Proof.normSub _ q9 _ _ _ _ _ q19 q12 (@Cash.Proof.left0 _ q9 _ _ _ _ _ q20 q21)
   have q23 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.eq _ _ _ q22 (@Kernel.e _ _ qi2 _ _ _ _ _ _ _ _ hz)
   have q24 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q16) rfl
   have q25 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   have q26 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
   have q27 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q28 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q29 := @Cash.Proof.mulL _ q9 _ _ _ _ _ _ (@Cash.Proof.mulL _ q9 _ _ _ _ _ _ q25 q26 q27) q24 q28
   have q30 := @Cash.Proof.preR _ q9 s _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q16)
   have q31 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   have q32 := @Cash.Proof.preR _ q9 s _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q33 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := @Cash.Proof.preR _ q9 s _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q13)
   have q35 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   let q36 := Cash.Proof.pre s (nat_lit 1) q10
   let q37 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
   let q38 := Cash.Proof.pre s (nat_lit 1) q13
   let q39 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q38
   have q40 := @Cash.Proof.mulL _ q9 _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ q9 q37 q39)
   let q41 := Cash.Proof.node q37 q39
   let q42 := Cash.Proof.pre s (nat_lit 1) q16
   let q43 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q42
   have q44 := @Cash.Proof.mulL _ q9 _ _ _ _ _ _ q40 q31 (@Cash.Proof.aj ℝ q9 q41 q43)
   have q45 := @Cash.Proof.heqMul _ q9 _ _ _ (@Cash.Proof.heqMul _ q9 _ _ _ q23 q29) q44
   have q46 := @Cash.Proof.preL _ q9 s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q47 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) (@Cash.Proof.normAtom ℝ q9 (Desk.e z)) q47
   have q49 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q50 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Desk.ht z) (nat_lit 1) Cash.Proof.eps)
   let q51 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q36
   have q52 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.ht z)) (@Cash.Proof.normNeg _ q9 _ _ _ q48 q49) (@Cash.Proof.ajs ℝ q9 q50 q51)
   have q53 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Desk.e x) 1 Cash.Proof.eps)
   have q54 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q9 s _ _ _ 1 q53) rfl
   have q55 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) (@Cash.Proof.normAtom ℝ q9 (Desk.e x)) q54
   let q56 := Cash.Proof.pre s (nat_lit 1) (Cash.Proof.pre (Desk.e x) (nat_lit 1) Cash.Proof.eps)
   have q57 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q58 := Cash.Proof.pre (Desk.ht x) (nat_lit 1) Cash.Proof.eps
   let q59 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q58
   let q60 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q56
   have q61 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.ht x)) (@Cash.Proof.normNeg _ q9 _ _ _ q55 q57) (@Cash.Proof.ajs ℝ q9 q59 q60)
   have q62 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q63 := @Cash.Proof.invConst _ q9 _ _ _ (@Cash.Proof.normNat ℝ q9 2) q62
   let q64 := Cash.Proof.pre (rdLog K) (nat_lit 1) Cash.Proof.eps
   have q65 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q64) rfl
   have q66 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (rdLog K)) q63 q65
   have q67 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (rdLog K) 2) q66
   have q68 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q69 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre W (nat_lit 1) Cash.Proof.eps)
   have q70 := @Cash.Proof.aj ℝ q9 q69 (Cash.Proof.leaf ⟨0, 1, 1⟩ q64)
   have q71 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 W) (@Cash.Proof.normNeg _ q9 _ _ _ q67 q68) q70
   have q72 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre W 1 Cash.Proof.eps)
   have q73 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q9 q4 _ _ _ 1 q72) rfl
   have q74 := @Cash.Proof.preL _ q9 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q64)
   have q75 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q74 rfl
   let q76 := Cash.Proof.pre q4 (nat_lit 1) (Cash.Proof.pre W (nat_lit 1) Cash.Proof.eps)
   let q77 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q76
   let q78 := Cash.Proof.pre q4 (nat_lit 1) q64
   let q79 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q78
   have q80 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q73 q75 (@Cash.Proof.ajs ℝ q9 q77 q79)
   have q81 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q71 q80
   have q82 := @Cash.Proof.preL ℝ q9 s Cash.Proof.eps q78 q78 1 (@Cash.Proof.epsL ℝ q9 q78)
   have q83 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q82 (@Eq.refl Bool true)
   have q84 := @Cash.Proof.preL ℝ q9 s Cash.Proof.eps q76 q76 1 (@Cash.Proof.epsL ℝ q9 q76)
   have q85 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
   let q86 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } (Cash.Proof.pre s (nat_lit 1) q78)
   let q87 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre s (nat_lit 1) q76)
   have q88 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q83 q85 (@Cash.Proof.aj ℝ q9 q86 q87)
   have q89 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) q81 q88
   let q90 := Cash.Proof.pre q7 (nat_lit 1) Cash.Proof.eps
   have q91 := @Cash.Proof.cLeaf ℝ q9 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.normNeg _ q9 _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q91
   let q93 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90
   have q94 := @Cash.Proof.aj ℝ q9 q86 (Cash.Proof.node q93 q87)
   have q95 := @Cash.Proof.left1 _ q9 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q87 q93) q94
   have q96 := @Cash.Proof.preL ℝ q9 q2 Cash.Proof.eps q90 q90 1 (@Cash.Proof.epsL ℝ q9 q90)
   have q97 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q96 (@Eq.refl Bool true)
   have q98 := @Cash.Proof.preL _ q9 q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q76)
   let q99 := Cash.Proof.pre q2 (nat_lit 1) q76
   have q100 := @Cash.Proof.preR ℝ q9 s (Cash.Proof.pre q2 1 Cash.Proof.eps) q76 q99 1 q98
   have q101 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
   let q102 := Cash.Proof.pre q2 (nat_lit 1) q90
   let q103 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q102
   let q104 := Cash.Proof.pre s (nat_lit 1) q99
   let q105 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q104
   have q106 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q97 q101 (@Cash.Proof.aj ℝ q9 q103 q105)
   have q107 := @Cash.Proof.preL _ q9 q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q78)
   let q108 := Cash.Proof.pre q2 (nat_lit 1) q78
   have q109 := @Cash.Proof.preR ℝ q9 s (Cash.Proof.pre q2 1 Cash.Proof.eps) q78 q108 1 q107
   have q110 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q109 (@Eq.refl Bool true)
   let q111 := Cash.Proof.pre s (nat_lit 1) q108
   let q112 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q111
   have q113 := @Cash.Proof.ajs ℝ q9 q112 (Cash.Proof.node q103 q105)
   have q114 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normSub _ q9 _ _ _ _ _ q89 q92 q95) (@Cash.Proof.mulR _ q9 _ _ _ _ _ _ q110 q106 q113)
   let q115 := Cash.Proof.node q60 q105
   have q116 := @Cash.Proof.right1 _ q9 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q60 q105) (@Cash.Proof.aj ℝ q9 q103 q115)
   have q117 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q103 q115) (Cash.Proof.node q59 q112)
   have q118 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q9 q59 q112) q117
   have q119 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   have q124 := @Cash.Proof.both ℝ q9 q60 q105 q122 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q121 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q125 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q119 q124 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q126 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf ℝ q9 q111 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q128 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q58
   let q129 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q111
   have q130 := @Cash.Proof.both ℝ q9 q59 q112 q128 q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q126 q127 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q131 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q125 q130 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q132 := @Cash.Proof.normNeg _ q9 q8 _ _ (@Cash.Proof.normAdd _ q9 _ _ _ _ _ q61 q114 q118) q131
   let q133 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q102
   let q134 := Cash.Proof.node q51 q133
   let q135 := Cash.Proof.node q122 q123
   have q136 := @Cash.Proof.right0 _ q9 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q51 q133) (@Cash.Proof.aj ℝ q9 q134 q135)
   let q137 := Cash.Proof.node q128 q129
   let q138 := Cash.Proof.node q134 q135
   have q139 := @Cash.Proof.aj ℝ q9 q138 (Cash.Proof.node q50 q137)
   have q140 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q9 q50 q137) q139
   have q142 := @Cash.Proof.normNeg _ q9 _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q143 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre r (nat_lit 1) Cash.Proof.eps)
   have q144 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 r) q142 (@Cash.Proof.azr ℝ q9 q143)
   have q145 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.ge _ _ _ q144 (@Kernel.nonneg _ _ qi2 _ _ _ _ _ _ _ _ hz)
   let q146 := Cash.Proof.node q143 q129
   have q147 := @Cash.Proof.left1 _ q9 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q129 q143) (@Cash.Proof.aj ℝ q9 q128 q146)
   let q148 := Cash.Proof.node q128 q146
   have q149 := @Cash.Proof.left1 _ q9 _ _ _ _ _ q147 (@Cash.Proof.aj ℝ q9 q50 q148)
   let q150 := Cash.Proof.node q50 q148
   have q151 := @Cash.Proof.left1 _ q9 _ _ _ _ _ q149 (@Cash.Proof.aj ℝ q9 q138 q150)
   have q152 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q153 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) q142 q152
   have q154 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.ge _ _ _ q153 hs
   let q155 := log (Nat.cast (radix ps k))
   let q156 := Cash.Proof.pre q155 (nat_lit 1) Cash.Proof.eps
   have q157 := @Cash.Proof.preL _ q9 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q156)
   have q158 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q157 rfl
   let q159 := Cash.Proof.pre q4 (nat_lit 1) q156
   let q160 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q159
   have q161 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q158 q73 (@Cash.Proof.ajs ℝ q9 q160 q77)
   have q162 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.node q77 q160) q79
   have q163 := @Cash.Proof.cLeaf ℝ q9 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.normNeg _ q9 _ _ _ (@Cash.Proof.normAtom ℝ q9 q155) q163
   let q165 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q156
   have q166 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q165 q69) (Cash.Proof.leaf ⟨0, 1, 1⟩ q64)
   have q167 := @Cash.Proof.left0 _ q9 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q69 q165) q166
   have q168 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normSub _ q9 _ _ _ _ _ q71 q164 q167) (@Cash.Proof.mulR _ q9 _ _ _ _ _ _ q161 q75 q162)
   have q169 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q107 rfl
   have q170 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   have q171 := @Cash.Proof.preL ℝ q9 q2 Cash.Proof.eps q159 q159 1 (@Cash.Proof.epsL ℝ q9 q159)
   have q172 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q171 (@Eq.refl Bool true)
   let q173 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q99
   let q174 := Cash.Proof.pre q2 (nat_lit 1) q159
   let q175 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q174
   have q176 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q170 q172 (@Cash.Proof.aj ℝ q9 q173 q175)
   let q177 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q108
   let q178 := Cash.Proof.node q173 q175
   have q179 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q169 q176 (@Cash.Proof.ajs ℝ q9 q177 q178)
   have q180 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q168 q179
   have q181 := @Cash.Proof.normAdd _ q9 _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q180 (@Cash.Proof.azl ℝ q9 (Cash.Proof.node q178 q177))
   let q182 := Cash.Proof.node q175 q17
   have q183 := @Cash.Proof.left1 _ q9 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q175 q17) (@Cash.Proof.aj ℝ q9 q173 q182)
   have q184 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q173 q182) q177
   have q185 := @Cash.Proof.normSub _ q9 _ _ _ _ _ q181 q15 (@Cash.Proof.left0 _ q9 _ _ _ _ _ q183 q184)
   have q186 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.ge _ _ _ q185 he
   have q187 := @Cash.Proof.preL ℝ q9 s Cash.Proof.eps q99 q99 1 (@Cash.Proof.epsL ℝ q9 q99)
   have q188 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 (@Eq.refl Bool true)
   have q189 := @Cash.Proof.preL _ q9 s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q13)
   have q190 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q189 rfl
   have q191 := @Cash.Proof.preL ℝ q9 s Cash.Proof.eps q174 q174 1 (@Cash.Proof.epsL ℝ q9 q174)
   have q192 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q191 (@Eq.refl Bool true)
   let q193 := Cash.Proof.pre s (nat_lit 1) q174
   let q194 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q193
   let q195 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q38
   have q196 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q192 q190 (@Cash.Proof.aj ℝ q9 q194 q195)
   let q197 := Cash.Proof.node q194 q195
   have q198 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q188 q196 (@Cash.Proof.ajs ℝ q9 q105 q197)
   have q199 := @Cash.Proof.preL ℝ q9 s Cash.Proof.eps q108 q108 1 (@Cash.Proof.epsL ℝ q9 q108)
   have q200 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q199 (@Eq.refl Bool true)
   have q201 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q197 q105) q112
   have q202 := @Cash.Proof.hmul _ q9 _ _ _ _ _ q154 q186 (@Cash.Proof.mulR _ q9 _ _ _ _ _ _ q198 q200 q201)
   have q203 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
   have q204 := @Cash.Proof.normMul ℝ q9 q4 q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨1, 0, 0⟩ q159) (@Cash.Proof.normAtom ℝ q9 q4)
     (@Cash.Proof.normAtom ℝ q9 q155) q203
   have q205 := @Cash.Proof.preL _ q9 s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q159)
   have q206 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 (@Eq.refl Bool true)
   have q207 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) q204 q206
   have q208 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 q159)) q93
   have q209 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ q9 s _ _ _ 1 q171) (@Eq.refl Bool true)
   let q210 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q193
   have q211 := @Cash.Proof.mulR _ q9 _ _ _ _ _ _ q209 q97 (@Cash.Proof.aj ℝ q9 q210 q103)
   have q212 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normSub _ q9 _ _ _ _ _ q207 q92 q208) q211
   let q213 := Cash.Proof.node q210 q103
   let q214 := Cash.Proof.node q213 q60
   have q215 := @Cash.Proof.left0 _ q9 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q60 q213) (@Cash.Proof.aj ℝ q9 q214 q59)
   have q216 := @Cash.Proof.preL _ q9 s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q16)
   have q217 := @Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
   have q218 := @Cash.Proof.normMul _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) (@Cash.Proof.normAtom ℝ q9 (Desk.e y)) q217
   have q219 := @Cash.Proof.cLeaf ℝ q9 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q220 := Cash.Proof.pre (Desk.ht y) (nat_lit 1) Cash.Proof.eps
   let q221 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q220
   have q222 := @Cash.Proof.normSub ℝ q9 (Desk.ht y) (s * Desk.e y) q221 q43 (Cash.Proof.node q221 q43) (@Cash.Proof.normAtom ℝ q9 (Desk.ht y)) (@Cash.Proof.normNeg _ q9 _ _ _ q218 q219) (@Cash.Proof.aj ℝ q9 q221 q43)
   have q223 := @Cash.Proof.cLeaf ℝ q9 q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.cLeaf ℝ q9 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q223 q224 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q226 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q220
   let q227 := Cash.Proof.node q60 q226
   have q228 := @Cash.Proof.left1 _ q9 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q60 q226) (@Cash.Proof.aj ℝ q9 q213 q227)
   let q229 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q42
   have q230 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q213 q227) (Cash.Proof.node q59 q229)
   have q231 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q228 (@Cash.Proof.aj ℝ q9 q59 q229) q230
   have q232 := @Cash.Proof.normSub _ q9 (pot s x + q2 * (s * (q4 * q155) - q7)) _ _ _ _ (@Cash.Proof.normAdd _ q9 _ _ _ _ _ q61 q212 q215) (@Cash.Proof.normNeg _ q9 _ _ _ q222 q225) q231
   have q233 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.ge _ _ _ q232 hy
   have q234 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Desk.ht z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q236 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q234 q235 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q237 := @Cash.Proof.normAdd _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.ht z)) (@Cash.Proof.normAtom ℝ q9 r) (@Cash.Proof.aj ℝ q9 q50 q143)
   let q238 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre (Desk.ht z) (nat_lit 1) Cash.Proof.eps)
   let q239 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre r (nat_lit 1) Cash.Proof.eps)
   have q240 := @Cash.Proof.aj ℝ q9 q221 (Cash.Proof.node q238 q239)
   have q241 := @Cash.Proof.normSub _ q9 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Desk.ht y)) (@Cash.Proof.normNeg _ q9 _ _ _ q237 q236) q240
   have q242 := @Kernel.ht' _ _ qi2 _ _ _ _ (@Laws.toGrading _ _ qi2 _ _ qi6) _ _ _ _ hz
   have q243 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.ge _ _ _ q241 q242
   have q244 := @Cash.Proof.cLeaf ℝ q9 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.left1 ℝ q9 q60 q226 q221 Cash.Proof.z q60 q244 (@Cash.Proof.azr ℝ q9 q60)
   have q246 := @Cash.Proof.left1 ℝ q9 q213 q227 q221 q60 q214 q245 (@Cash.Proof.aj ℝ q9 q213 q60)
   let q247 := Cash.Proof.node q229 q239
   have q248 := @Cash.Proof.left1 _ q9 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q229 q239) (@Cash.Proof.aj ℝ q9 q59 q247)
   let q249 := Cash.Proof.node q59 q247
   have q250 := @Cash.Proof.right1 _ q9 _ _ _ _ _ q248 (@Cash.Proof.aj ℝ q9 q238 q249)
   have q251 := @Cash.Proof.aj ℝ q9 q214 (Cash.Proof.node q238 q249)
   have q252 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q246 q250 q251
   let q253 := Cash.Proof.node q239 q112
   have q254 := @Cash.Proof.right1 _ q9 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q112 q239) (@Cash.Proof.aj ℝ q9 q229 q253)
   let q255 := Cash.Proof.node q229 q253
   have q256 := @Cash.Proof.right1 _ q9 _ _ _ _ _ q254 (@Cash.Proof.aj ℝ q9 q59 q255)
   let q257 := Cash.Proof.node q59 q255
   have q258 := @Cash.Proof.right1 _ q9 _ _ _ _ _ q256 (@Cash.Proof.aj ℝ q9 q238 q257)
   have q259 := @Cash.Proof.cLeaf ℝ q9 q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q260 := Cash.Proof.node q195 q103
   have q261 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q259 (@Cash.Proof.aj ℝ q9 q195 q103) (@Cash.Proof.azl ℝ q9 q260)
   have q262 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q261 (@Cash.Proof.ajs ℝ q9 q105 q60) (@Cash.Proof.aj ℝ q9 q260 q115)
   let q263 := Cash.Proof.node q260 q115
   let q264 := Cash.Proof.node q238 q257
   have q265 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q262 q258 (@Cash.Proof.aj ℝ q9 q263 q264)
   have q266 := @Cash.Proof.hadd _ q9 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q202 (@Cash.Proof.hadd _ q9 _ _ _ _ _ q233 q243 q252) q265
   have q267 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q268 := @Cash.Proof.both ℝ q9 q122 q123 q60 q105 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q267 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q269 := @Cash.Proof.cLeaf ℝ q9 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q270 := @Cash.Proof.right1 ℝ q9 q195 q103 q133 Cash.Proof.z q195 q269 (@Cash.Proof.azr ℝ q9 q195)
   let q271 := Cash.Proof.node q51 q195
   have q272 := @Cash.Proof.left1 ℝ q9 q51 q133 q260 q195 q271 q270 (@Cash.Proof.aj ℝ q9 q51 q195)
   have q273 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q272 q268 (@Cash.Proof.azr ℝ q9 q271)
   have q274 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @Cash.Proof.cLeaf ℝ q9 q111 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q276 := @Cash.Proof.both ℝ q9 q143 q129 q239 q112 Cash.Proof.z Cash.Proof.z Cash.Proof.z q235 q275 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q277 := @Cash.Proof.right1 ℝ q9 q229 q253 q146 Cash.Proof.z q229 q276 (@Cash.Proof.azr ℝ q9 q229)
   have q278 := @Cash.Proof.both ℝ q9 q128 q146 q59 q255 Cash.Proof.z q229 q229 q274 q277 (@Cash.Proof.azl ℝ q9 q229)
   have q279 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q234 q278 (@Cash.Proof.azl ℝ q9 q229)
   have q280 := @Cash.Proof.both ℝ q9 q138 q150 q263 q264 q271 q229 (Cash.Proof.node q271 q229) q273 q279 (@Cash.Proof.aj ℝ q9 q271 q229)
   have q282 := @Cash.Proof.cLeaf ℝ q9 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q283 := @Cash.Proof.both _ q9 _ _ _ _ _ _ _ q49 q282 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q284 := @Cash.Proof.both ℝ q9 q41 q43 q271 q229 Cash.Proof.z Cash.Proof.z Cash.Proof.z q283 q224 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q286 := fun (q1 : ¬pot s z ≤ q8) => have q141 := (@Cash.Proof.certify _ q9 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ q9 _ _ _ _ _ q52 q132 q140) (Cash.Proof.negLE _ _ _ q1) :);
     have q281 := (@Cash.Proof.hadd _ q9 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd _ q9 _ _ _ _ _ q141 q145 q151) q266 q280 :); have q285 := (@Cash.Proof.hadd ℝ q9 Cash.Proof.Kind.eq Cash.Proof.Kind.gt
     (Cash.Proof.node q41 q43) (Cash.Proof.node q271 q229) Cash.Proof.z q45 q281 q284 :); (@Cash.Proof.hfalse _ q9 q285 :)
   exact Classical.byContradiction q286)

end OAI.NumberTheory.RankCircuits.DES
