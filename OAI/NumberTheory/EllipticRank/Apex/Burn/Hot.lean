-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burn.Vent
public import OAI.NumberTheory.EllipticRank.Apex.Loss
public import OAI.NumberTheory.RankCircuits.Aero.Chipped

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

/-- Eventual earnings (baseline target plus credit, less arbitrarily
small error), from `yield_est` in hot and steep limits. Baseline
and shifts from Vent, multinomial losses vanishing. -/
lemma gross_lower [CharZero L] {R : F.Slot → ℝ} {q : ℝ}
    (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ j, 0 ≤ h j)
    (e : ℝ) (he : -(target D (fun _ => a) + F.payoff R q h) < e) :
    ∀ᶠ x in turn d r, ↑(c.fee d x.1 x.2 - e) ≤ c.gross d x.1 x.2 a h := by
  let b := target D (fun _ => a)
  obtain ⟨δ,pos,slack,gap⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ < (e + b + F.payoff R q h)/2 ∧
      ∀ s, δ < (C.mass (D s)-R s)/3 := by
    refine Eventually.exists (f := 𝓝[>] (0:ℝ))
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((gt_mem_nhds (by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have qq5 := fun (qq1 : ¬0 < ((e + target D fun x => a) + Fleet.payoff F R q h) / 2) => have qq3 : ((((e + target D fun x => a) + Fleet.payoff F R q h) / 2) : ℝ) ≤ 0 := ((not_lt.mp qq1) :);
                                       (lt_irrefl _ (by linear_combination qq3 + (1 / 2) * he : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction qq5))).and
          (eventually_all.mpr fun s => gt_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                        have qq6 := fun (qq1 : ¬0 < (Frame.mass C (D s) - R s) / 3) => have qq3 : (((Frame.mass C (D s) - R s) / 3) : ℝ) ≤ 0 := ((not_lt.mp qq1) :);
                                                          have qq4 : ((R s) : ℝ) < (Frame.mass C (D s)) := ((rate s) :); (lt_irrefl _ (by linear_combination qq3 + (1 / 3) * qq4 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction qq6))))))
  let M s := C.mass (D s) + 2*δ
  have lo : ∀ᶠ x in turn d r, ∀ s, 1/q ≤ x.2.t*R s :=
    eventually_all.mpr fun s =>
      ((heat d r).atTop_mul_const (show 0 < R s from (wet s.1).rate s.2)).eventually
        (eventually_ge_atTop _)
  have an : 0 ≤ a := zero_le_one.trans ha
  filter_upwards [lo,c.bounds d r (fun _ => a) (fun _ => an) pos,
    eventually_all.mpr (fun s => c.upper_shift d r a s 1 an (by positivity) pos),
    eventually_all.mpr (fun s => c.upper_shift d r a s (-1) an (by (set_option backward.isDefEq.respectTransparency false in
                                                                    have qq4 := fun (qq1 : ¬0 ≤ a + -1) => have qq2 : ((a + -1) : ℝ) < 0 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq2 + ha : (0 : ℝ) < 0) :)
                                                                    exact Classical.byContradiction qq4)) pos),
    (heat d r).eventually (eventually_ge_atTop (1/δ)),
    (heat d r).eventually (Reg.eventually_loss d.v d.ultra d.k d.k_nn M pos)]
      with x high bnd plus minus huge loss
  have tp := d.tpos x.2
  refine le_trans (EReal.coe_le_coe ?_) ((c.gas d x.1 x.2).yield_est
    (d.price x.2) R q wet _ tp high _ (fun j => div_nonneg (hn j) tp.le) _ _
    bnd.1 (fun s => M s * x.2.t) (1/x.2.t) (by positivity) ?_ ?_ δ
    (fun _ _ _ => loss _ (d.log_w x.2)))
  · rw [show (x.2.t : ℝ) * F.payoff R q (fun j => h j / x.2.t) =
        F.payoff R q h by
      simp [Fleet.payoff,Finset.mul_sum,←mul_assoc,mul_div_cancel₀ _ tp.ne']]
    unfold b at slack
    linarith only [slack]
  · intro s
    refine (plus s).trans (EReal.coe_le_coe ?_)
    rw [mul_comm (M s), ←mul_assoc,div_mul_cancel₀ _ tp.ne']
    unfold M; linarith only
  · intro s
    rw [←neg_div]
    refine (minus s).trans (EReal.coe_le_coe ?_)
    rw [mul_add,←mul_assoc (_ / _),div_mul_cancel₀ _ tp.ne']
    rw [neg_div]
    have bound : 1/(x.2.t:ℝ) ≤ δ := by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qqi1 qqi2 _
                                        let qq2 : ℝ := Nat.cast x.2.t
                                        let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        let qq4 := qq2⁻¹
                                        let qq5 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                        have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq5) rfl
                                        have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.normAtom ℝ qq3 qq4) qq6
                                        have qq8 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 δ) qq8
                                        have qq10 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 qq2) qq7) qq9 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq12 := Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps
                                        have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq12) rfl
                                        have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (@Cash.Proof.normAtom ℝ qq3 (δ⁻¹)) qq13
                                        have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 1 δ) qq14) qq15
                                        have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) qq16 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 huge
                                        have qq19 := Cash.Proof.preR qq2 _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq5)
                                        have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
                                        have qq21 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq12)
                                        have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq21 rfl
                                        let qq23 := Cash.Proof.pre qq2 1 qq5
                                        let qq24 := Cash.Proof.pre qq4 1 qq12
                                        have qq25 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq24)
                                        have qq26 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq12)
                                        have qq27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
                                        let qq28 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                        have qq29 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq28)
                                        have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq29 rfl
                                        let qq31 := Cash.Proof.pre δ 1 qq12
                                        have qq32 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 qq28)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq31)
                                        have qq33 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq20 qq22 qq25) (Cash.Proof.mulR _ _ _ _ _ _ qq30 qq27 qq32) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                          (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq35 := @Cash.Proof.cLeaf ℝ qq3 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) qq35
                                        let qq37 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq28
                                        have qq38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq36 (@Cash.Proof.azl ℝ qq3 qq37)
                                        have qq40 := fun (qq34 : qq2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq38 qq34
                                        have qq42 := @Cash.Proof.cLeaf ℝ qq3 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq43 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq5)
                                        have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                                        have qq45 := @Cash.Proof.normMul ℝ _ qq2 qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq28) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) (@Cash.Proof.normAtom ℝ qq3 qq2)
                                          (@Cash.Proof.normAtom ℝ qq3 qq4) qq44
                                        have qq46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq45 qq42) (@Cash.Proof.aj ℝ _ _ _)
                                        have qq48 := fun (qq41 : qq2 * qq4 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq46 qq41
                                        have qq49 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 qq2))
                                        have qq51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq3)
                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) tp
                                        have qq52 := @Cash.Proof.cLeaf ℝ qq3 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq54 := fun (qq50 : Cash.Proof.Holds Cash.Proof.Kind.eq qq37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq50 qq51 qq52)
                                        have qq55 := Or.resolve_left (Or.imp qq40 qq48 (And.right (And.right qq49))) qq54
                                        let qq57 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
                                        have qq58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq9 (@Cash.Proof.azl ℝ qq3 qq57)
                                        have qq60 := fun (qq56 : δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq58 qq56
                                        have qq62 := @Cash.Proof.cLeaf ℝ qq3 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ δ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 δ) (@Cash.Proof.normAtom ℝ qq3 (δ⁻¹)) (@Cash.Proof.mLeaf ℝ _ _ qq12 qq31 _ _ _ qq26 rfl)) qq62
                                        let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq31
                                        have qq65 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq64
                                        have qq66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq63 qq65
                                        have qq68 := fun (qq61 : δ * δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq66 qq61
                                        have qq69 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 δ))
                                        have qq71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        have qq72 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                        have qq73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 δ) qq71 qq72
                                        have qq74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq73 pos
                                        have qq75 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq77 := fun (qq70 : Cash.Proof.Holds Cash.Proof.Kind.eq qq57) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq70 qq74 qq75)
                                        have qq78 := Or.resolve_left (Or.imp qq60 qq68 (And.right (And.right qq69))) qq77
                                        have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                        have qq80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq31) rfl
                                        have qq81 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq82 := Cash.Proof.hadd _ _ _ _ _ qq55 (Cash.Proof.heqMul _ _ _ qq78 qq81) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
                                        have qq84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                        have qq85 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
                                        have qq86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (δ⁻¹)) qq84 qq85
                                        have qq88 := fun (qq83 : 0 < δ⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq86 qq83
                                        have qq91 := fun (qq89 : δ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq58 qq89
                                        have qq94 := fun (qq92 : Cash.Proof.Holds Cash.Proof.Kind.ge qq57) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq92 qq74 qq75)
                                        have qq95 := Or.resolve_right (Or.imp qq88 qq91 (And.left qq69)) qq94
                                        have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                        have qq97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq26 rfl
                                        let qq98 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq24
                                        have qq99 := Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@Cash.Proof.ajs ℝ qq3 qq98 qq64)
                                        have qq100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq26 rfl
                                        have qq101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                                        let qq102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 qq28)
                                        have qq103 := Cash.Proof.mulR _ _ _ _ _ _ qq101 qq100 (@Cash.Proof.ajs ℝ qq3 qq102 qq64)
                                        have qq104 := @Cash.Proof.aLeaf ℝ qq3 qq31 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                        let qq105 := Cash.Proof.node qq102 qq98
                                        have qq106 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq31) qq105
                                        have qq107 := Cash.Proof.both _ _ _ _ _ _ _ qq104 (@Cash.Proof.aj ℝ qq3 qq102 qq98) qq106
                                        have qq109 := @Cash.Proof.aLeaf ℝ qq3 qq31 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let qq110 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                                        have qq111 := Cash.Proof.left1 _ _ _ _ _ qq109 (@Cash.Proof.aj ℝ qq3 qq110 qq64)
                                        have qq112 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq110 qq64) qq105
                                        have qq115 := fun (qq1 : ¬1 / qq2 ≤ δ) => have qq11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq10 (Cash.Proof.negLE _ _ _ qq1) :);
                                          have qq108 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq74 qq18 qq103) (Cash.Proof.hmul _ _ _ _ _ qq11 qq95 qq99) qq107 :);
                                          have qq113 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq82 qq108 (Cash.Proof.right0 _ _ _ _ _ qq111 qq112) :);
                                          have qq114 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq11 qq18 qq33) qq113 (@Cash.Proof.both ℝ _ _ _ _ qq105 _ _ _
                                          (@Cash.Proof.both ℝ _ _ _ qq110 qq64 _ _ _ qq42 qq62 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ qq102 qq98 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                          (@Cash.Proof.cLeaf ℝ _ qq24 _ _ rfl) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq114 :)
                                        exact Classical.byContradiction qq115)
    linarith only [gap s,bound]

end Cage

/-- Literal return from slot installation and flash, by splicing in gas
(`board_est`) and passing through Aero spin. -/
theorem hydro [CharZero L] (d : Aero.Inner K L) (r : d.Rep S) (hd : d.Nominal) :
    Hydro (d.engine r hd (Row S L)) := by
  constructor
  · intro α _ _ x t _ fresh s
    refine d.fare_eq r (.of_forall fun n i => ?_)
    rw [d.board_fresh i n x fresh (by simp [vars]),map_zero,Inner.fold,
      same (mask_zero ..),model_coin _ _ (d.rentUp_eq i (s n).strict),
      ←map_add,add_neg_cancel,map_zero,add_zero]
  · intro F C D R q wet rate a ha h hn α _ _ x t c f inj fresh
    let p := Cage.target D (fun _ => a) + F.payoff R q h
    suffices d.fare r x t ≤ d.fare r x (t + c.ignite f + Cage.flash f a h) + ↑(-p) by
      exact (add_le_add_left this (p:EReal)).trans_eq (by
        rw [add_assoc,←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]
        rfl)
    refine d.fare_charge r fun e he => ?_
    filter_upwards [eventually_curry_iff.mp (c.gross_lower d r wet rate ha hn e he)]
      with n hn'
    filter_upwards [hn'] with i hi
    exact c.board_est d n i f _ _ x t inj fresh hi

end OAI.NumberTheory.EllipticRank.Apex
