-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Codec
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Flow (Ctx Test)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S} {I α : Type} [Fintype I]

variable [Laws P]

lemma grouped (x : Desk P α) (v : FinPlace F) (k : ℕ) (s : ℝ)
    (f : α → I → 𝓞 K) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) cost)
    (t) :
    x.ctx.Q (some v) 0 (t + Test.exact s (mods (v.1.val^k) f)) ≤
      x.ctx.Q (some v) 0 t + Fintype.card I * cost := by
  classical
  let U (i : I) : Test (ports S (some v)) α :=
    Test.exact s fun a => mods (v.1.val^k) f a i
  have le (b : Finset I) : x.ctx.Q (some v) 0 (t + ∑ i ∈ b, U i) ≤
      x.ctx.Q (some v) 0 t + b.card * cost := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_comm (U i), ← add_assoc]
      refine (h i _).trans ?_
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _ _ _
       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q3 := @Cash.Proof.normAtom ℝ q2 (Ctx.Q (Desk.ctx x) (some v) 0 t)
       have q4 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Finset.card b))
       have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre cost 1 Cash.Proof.eps)
       have q6 := Cash.Proof.preL (Nat.cast (Finset.card b)) _ _ _ 1 q5
       have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
       have q8 := Cash.Proof.normMul _ _ _ _ _ q4 (@Cash.Proof.normAtom ℝ q2 cost) q7
       have q9 := Cash.Proof.normAdd _ _ _ _ _ q3 q8 (@Cash.Proof.ajs ℝ _ _ _)
       have q10 := @Cash.Proof.normAtom ℝ q2 (Ctx.Q (Desk.ctx x) (some v) 0 (t + ∑ x ∈ b, U x))
       have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Ctx.Q (Desk.ctx x) (some v) 0 (t + ∑ x ∈ b, U x)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Ctx.Q (Desk.ctx x) (some v) 0 t) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Ctx.Q (Desk.ctx x) (some v) 0
         (t + ∑ x ∈ b, U x)) 1 Cash.Proof.eps))
       have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card b)) 1 (Cash.Proof.pre cost 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Ctx.Q (Desk.ctx x)
         (some v) 0 t) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Ctx.Q (Desk.ctx x) (some v) 0 (t + ∑ x ∈ b, U x)) 1 Cash.Proof.eps)))
       have q14 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q11) (Cash.Proof.left1 _ _ _ _ _ q12 q13)
       have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 ih
       have q16 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 (Finset.card b) 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ q4 (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _))
       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
       have q18 := Cash.Proof.mulL _ _ _ _ _ _ q17 q7 (@Cash.Proof.aj ℝ _ _ _)
       have q19 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q2 cost) q18
       have q20 := Cash.Proof.normAdd _ _ _ _ _ q3 q19 (@Cash.Proof.ajs ℝ _ _ _)
       have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre cost 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Finset.card b)) 1 (Cash.Proof.pre cost 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Ctx.Q (Desk.ctx x) (some v) 0 t) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ cost _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 cost) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.normNeg _ _ _ q20 q25) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
         (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q21 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       have q29 := fun (q1 : ¬Ctx.Q (Desk.ctx x) (some v) 0 (t + ∑ x ∈ b, U x) + cost ≤ Ctx.Q (Desk.ctx x) (some v) 0 t + Nat.cast (Finset.card b + 1) * cost) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26
         (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q28 := (Cash.Proof.hadd _ _ _ _ _ q15 q27 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q24 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
         (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q28 :)
       exact Classical.byContradiction q29)
  rw [← Finset.card_univ]
  refine (x.ctx.Q_mono _ _ ?_).trans (le Finset.univ)
  apply add_le_add le_rfl
  exact Test.exact_le.mpr fun _ _ a =>
    funext fun i => a.eq (Test.le_sum (T := U) (Finset.mem_univ i))

lemma grouped0 (x : Desk P α) (v : FinPlace F) (k : ℕ) (s : ℝ)
    (f : α → I → 𝓞 K) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) cost)
    : x.ctx.Q (some v) 0 (Test.exact s (mods (v.1.val^k) f)) ≤
      Fintype.card I * cost := by
  simpa using grouped x v k s f cost h 0

lemma charge (x : Desk P α) (v : FinPlace F) (k : ℕ) {s : ℝ} (hs : 0 < s)
    (f : α → I → 𝓞 K) (hf : Function.Injective f) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) (s * cost)) :
    x.e ≤ Config.rangeLog (highs (v.1.val^k) f) + Fintype.card I * cost := by
  let q := v.1.val^k
  have h₁ := grouped x v k s f _ h (Test.exact s (highs q f))
  rw [← Ctx.Q_pair, x.ctx.Q_exact_inj (some v) 0 (f := fun a => (highs q f a, mods q f a)) (fun _ => hs.le)
    (fun _ _ e => hf (recover_many (Prod.mk.inj e).2 (Prod.mk.inj e).1))] at h₁
  change (∑ _ : Unit, (s - 0) * x.e) ≤ _ at h₁
  rw [Fintype.sum_unique, sub_zero] at h₁
  have h₂ := (Flow.Laws.aligned x.ctx (some v) _ hs.le _).trans
    (mul_le_mul_of_nonneg_left (x.H_le (highs q f)) hs.le)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5 _
   have qq5 := fun (qq1 : (¬Desk.e x ≤ Config.rangeLog (highs (v.fst.val ^ k) f) + Nat.cast (Fintype.card I) * cost :)) =>
     have qq2 : ((Config.rangeLog (highs (v.fst.val ^ k) f) + Nat.cast (Fintype.card I) * cost :) : ℝ) < (Desk.e x) := ((not_le.mp qq1) :);
     have qq3 : ((Ctx.Q (Desk.ctx x) (some v) 0 (Test.exact s (highs q f))) : ℝ) ≤ (s * Config.rangeLog (highs q f)) := (h₂ :); (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr qq2) (sub_pos.mpr hs)) + qq3 + h₁ : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq5)

variable [IsGalois ℚ K] [Rebates P]

lemma one_cap (ι : K →+* F) (m : ℕ) (p : Nat.Primes) (hp : ¬ (p.val : ℤ) ∣ discr K)
    (x : Batch P K) (b : Band) (hb : b.b ≤ 2*b.a) (tag : x.Tagged ι b m)
    (budget : ℝ)
    (high : Config.rangeLog (highs (p.val^m) x.signal) ≤
      x.N * (budget - finrank ℚ K * log (p.val^m : ℕ))) :
    x.e ≤ budget - m*b.ell := by
  have lp : 0 < log p.val := log_pos (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast p.val) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast p.val)) q3
                                          have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.val) 1 Cash.Proof.eps))
                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                          have q8 := Nat.Prime.two_le (@Subtype.property ℕ (fun p => Nat.Prime p) p)
                                          have q9 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 p.val q8
                                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q10
                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast p.val)) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                          have q13 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.val) 1 Cash.Proof.eps))
                                          have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q9) (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                                          have q17 := fun (q1 : @Not (@LT.lt ℝ _ 1 (Nat.cast p.val))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                            have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q15 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                            (Cash.Proof.hfalse q16 :)
                                          exact Classical.byContradiction q17))
  obtain ⟨s,hs,h⟩ := exists_between (div_pos lp b.pos')
  let v : FinEmb F p := Classical.ofNonempty
  have c := charge x.desk ⟨p,v⟩ m hs x.signal x.inj _ (fun i =>
    (Rebates.rebate K p hp v).tag _ b hb m ι _ (tag i) s hs ((lt_div_iff₀ b.pos').mp h))
  rw [Nat.cast_pow, log_pow] at high
  change x.desk.e ≤ Config.rangeLog (highs (p.val^m) x.signal) + x.N * _ at c
  rw [Batch.e, div_le_iff₀ x.N_pos]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _
   have q4 := fun (q1 : ¬Desk.e x.desk ≤ (budget - Nat.cast m * Band.ell b) * Batch.N x) => have q2 : (((budget - Nat.cast m * Band.ell b) * Batch.N x) : ℝ) < (Desk.e x.desk) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination high + c + q2 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q4)

variable (P)

theorem caps (ι : K →+* F) (m : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ Caps P ι m T := by
  obtain ⟨n,h,hn⟩ := Nat.exists_infinite_primes ((discr K).natAbs + 1)
  let p : Nat.Primes := ⟨n,hn⟩
  have hp : ¬ (p.val : ℤ) ∣ discr K := by
    intro d
    have : n ≤ (discr K).natAbs := Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero K)
    exact Nat.not_lt_of_ge this h
  obtain ⟨T,hT⟩ := safe_exists (K := K) (pow_pos p.property.pos m)
  refine ⟨T,hT.nn,?_,?_⟩
  · intro x b hb tag w hw
    have := x.desk.finite
    have := x.desk.nonempty
    apply one_cap ι m p hp x b hb tag
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ qi5
     let q2 := Config.rangeLog (highs (p.val ^ m) x.signal)
     have q3 := @to_charZero _ _ qi4
     let q4 : ℝ := Nat.cast (finrank ℚ K)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := log (Nat.cast (p.val ^ m))
     let q7 := Batch.N x * (q4 * (w + T * rexp (-w) - rdLog K / 2) - q4 * q6)
     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q9 : ℝ := Nat.cast (Fintype.card x.I)
     have q10 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (rexp (-w)) 1 Cash.Proof.eps)
     have q11 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q8 T _ _ _ 1 q10) rfl
     have q12 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 T) (@Cash.Proof.normAtom ℝ q8 (rexp (-w))) q11
     let q13 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre w (nat_lit 1) Cash.Proof.eps)
     let q14 := Cash.Proof.pre T (nat_lit 1) (Cash.Proof.pre (rexp (-w)) (nat_lit 1) Cash.Proof.eps)
     let q15 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q14
     have q16 := @Cash.Proof.normAdd _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 w) q12 (@Cash.Proof.aj ℝ q8 q13 q15)
     have q17 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q18 := @Cash.Proof.invConst _ q8 _ _ _ (@Cash.Proof.normNat ℝ q8 2) q17
     let q19 := Cash.Proof.pre (rdLog K) (nat_lit 1) Cash.Proof.eps
     have q20 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q8 q19) rfl
     have q21 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rdLog K)) q18 q20
     have q22 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (rdLog K) 2) q21
     have q23 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q24 := @Cash.Proof.ajs ℝ q8 q15 (Cash.Proof.leaf ⟨0, 1, 1⟩ q19)
     let q25 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q19) q15
     have q26 := @Cash.Proof.left1 _ q8 _ _ _ _ _ q24 (@Cash.Proof.aj ℝ q8 q13 q25)
     have q27 := @Cash.Proof.normSub _ q8 _ _ _ _ _ q16 (@Cash.Proof.normNeg _ q8 _ _ _ q22 q23) q26
     let q28 := Cash.Proof.pre q6 (nat_lit 1) Cash.Proof.eps
     have q29 := @Cash.Proof.cLeaf ℝ q8 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @Cash.Proof.normNeg _ q8 _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q29
     have q31 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q13 q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
     have q32 := @Cash.Proof.preL _ q8 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q19)
     have q33 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q32 rfl
     have q34 := @Cash.Proof.preL _ q8 q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q14)
     have q35 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
     let q36 := Cash.Proof.pre q4 (nat_lit 1) q19
     let q37 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q36
     let q38 := Cash.Proof.pre q4 (nat_lit 1) q14
     let q39 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q38
     have q40 := @Cash.Proof.mulR _ q8 _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ q8 q37 q39)
     have q41 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre w 1 Cash.Proof.eps)
     have q42 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ q8 q4 _ _ _ 1 q41) rfl
     let q43 := Cash.Proof.pre q4 (nat_lit 1) (Cash.Proof.pre w (nat_lit 1) Cash.Proof.eps)
     let q44 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q43
     let q45 := Cash.Proof.node q37 q39
     have q46 := @Cash.Proof.mulR _ q8 _ _ _ _ _ _ q42 q40 (@Cash.Proof.ajs ℝ q8 q44 q45)
     have q47 := @Cash.Proof.preL ℝ q8 q4 Cash.Proof.eps q28 q28 1 (@Cash.Proof.epsL ℝ q8 q28)
     have q48 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 (@Eq.refl Bool true)
     let q49 := Cash.Proof.pre q4 (nat_lit 1) q28
     have q50 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q45 q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
     have q51 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normSub _ q8 _ _ _ _ _ q27 q30 q31) (@Cash.Proof.mulR _ q8 _ _ _ _ _ _ q46 q48 q50)
     have q52 := @Cash.Proof.preL ℝ q8 q9 Cash.Proof.eps q36 q36 1 (@Cash.Proof.epsL ℝ q8 q36)
     have q53 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q52 (@Eq.refl Bool true)
     have q54 := @Cash.Proof.preL ℝ q8 q9 Cash.Proof.eps q38 q38 1 (@Cash.Proof.epsL ℝ q8 q38)
     have q55 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
     let q56 := Cash.Proof.pre q9 (nat_lit 1) q36
     let q57 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q56
     let q58 := Cash.Proof.pre q9 (nat_lit 1) q38
     let q59 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q58
     have q60 := @Cash.Proof.mulR _ q8 _ _ _ _ _ _ q53 q55 (@Cash.Proof.ajs ℝ q8 q57 q59)
     have q61 := @Cash.Proof.preL ℝ q8 q9 Cash.Proof.eps q43 q43 1 (@Cash.Proof.epsL ℝ q8 q43)
     have q62 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
     let q63 := Cash.Proof.node q59 q57
     let q64 := Cash.Proof.pre q9 (nat_lit 1) q43
     let q65 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q64
     have q66 := @Cash.Proof.mulR _ q8 _ _ _ _ _ _ q60 q62 (@Cash.Proof.ajs ℝ q8 q63 q65)
     have q67 := @Cash.Proof.preL ℝ q8 q9 Cash.Proof.eps q49 q49 1 (@Cash.Proof.epsL ℝ q8 q49)
     have q68 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 (@Eq.refl Bool true)
     let q69 := Cash.Proof.pre q9 (nat_lit 1) q49
     let q70 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q69
     have q71 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.node q65 q63) q70
     have q72 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q51 (@Cash.Proof.mulR _ q8 _ _ _ _ _ _ q66 q68 q71)
     let q73 := Cash.Proof.pre q2 (nat_lit 1) Cash.Proof.eps
     have q74 := @Cash.Proof.cLeaf ℝ q8 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := @Cash.Proof.normNeg _ q8 _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q74
     let q76 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q73
     let q77 := Cash.Proof.node q65 q76
     have q78 := @Cash.Proof.left0 _ q8 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q65 q76) (@Cash.Proof.aj ℝ q8 q77 q63)
     have q79 := @Cash.Proof.aj ℝ q8 q70 (Cash.Proof.node q77 q63)
     have q80 := @Cash.Proof.normSub _ q8 _ _ _ _ _ q72 q75 (@Cash.Proof.left1 _ q8 _ _ _ _ _ q78 q79)
     have q81 := @Safe.box _ _ qi4 _ _ _ _ _ (@Batch.lanes_ne _ _ qi2 S P K qi3 x) qi5 this hT _ _ (scale_guard w T) _ hw
     have q82 := @Cash.Proof.certify _ q8 Cash.Proof.Kind.ge _ _ _ q80 q81
     have q83 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q27 q46
     have q84 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
     have q86 := @Cash.Proof.normMul ℝ q8 q4 q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (@Cash.Proof.normAtom ℝ q8 q4)
       (@Cash.Proof.normAtom ℝ q8 q6) q85
     have q87 := @Cash.Proof.normSub _ q8 _ _ _ _ _ q83 (@Cash.Proof.normNeg _ q8 _ _ _ q86 q84) q50
     have q88 := @Cash.Proof.normMul _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q87 (@Cash.Proof.mulR _ q8 _ _ _ _ _ _ q66 q68 q71)
     have q89 := @Cash.Proof.cLeaf ℝ q8 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := @Cash.Proof.cLeaf ℝ q8 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q93 := @Cash.Proof.both ℝ q8 q59 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.leaf ⟨1, 0, 1⟩ q56) Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q92 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q94 := @Cash.Proof.both _ q8 _ _ _ _ _ _ _ q90 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q95 := @Cash.Proof.both _ q8 _ _ _ _ _ _ _ q89 q94 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q96 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q73
     let q97 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q64
     let q98 := Cash.Proof.node q97 q96
     let q99 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q58) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q56)
     have q100 := @Cash.Proof.right0 _ q8 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q96 q97) (@Cash.Proof.aj ℝ q8 q98 q99)
     have q101 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (Cash.Proof.node q98 q99)
     have q102 := @Cash.Proof.normSub _ q8 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normNeg _ q8 q7 _ _ q88 q95) (@Cash.Proof.right1 _ q8 _ _ _ _ _ q100 q101)
     have q104 := @Cash.Proof.cLeaf ℝ q8 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @Cash.Proof.both ℝ q8 q65 q76 q97 q96 Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q104 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q106 := @Cash.Proof.both ℝ q8 q77 q63 q98 q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q107 := @Cash.Proof.both ℝ q8 q70 (Cash.Proof.node q77 q63) (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (Cash.Proof.node q98 q99) Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q109 := fun (q1 : ¬q2 ≤ q7) => have q103 := (@Cash.Proof.certify _ q8 Cash.Proof.Kind.gt _ _ _ q102 (Cash.Proof.negLE _ _ _ q1) :); (@Cash.Proof.hfalse _ q8 (@Cash.Proof.hadd _ q8 _ _ _ _ _ q82 q103 q107) :)
     exact Classical.byContradiction q109)
  · intro x b hb tag w hw
    have := x.desk.finite
    have := x.desk.nonempty
    exact one_cap ι m p hp x b hb tag _ (hT.rms w x.signal hw)

end OAI.NumberTheory.RankCircuits.DES
