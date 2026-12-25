-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Seeder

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

variable [Laws P] {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]
variable {z f : Batch.On P K (N × Fin t.L)} {x : Batch.On P K N}

namespace Seeder

variable (a : Seeder ι t s D ε v z f)

/-- Equip with filler as message, low as sole sensor. -/
def rig : Rig P (N → 𝓞 K) Unit (N × Fin t.L → 𝓞 K) :=
  equip a.up a.Y (Refundable.zero (f.signal ∘ Prod.snd)) (fun _ => z.signal ∘ Prod.fst) (by
    intro _ _ e
    exact Prod.ext (z.inj (congrFun (Prod.mk.inj e).2 ())) (f.inj (Prod.mk.inj e).1))

theorem low : Holds z.desk a.y (Prod.fst ∘ a.p) :=
  (Holds.fst ..).comp (upgrade_holds a.up)

theorem filler : Holds f.desk a.y (Prod.snd ∘ a.p) :=
  (Holds.snd ..).comp (upgrade_holds a.up)

theorem liquid : a.rig.y.liquid a.rig.ticket ≤ z.desk.ht + f.desk.ht :=
  (a.up.liquid 0).trans (z.desk.ht_pair f.desk)

variable [Nonempty N] (g : Gap t s ε)
include g

theorem entropy :
    s.low.e f.batch + s.low.e z.batch ≤ t.eu K N * a.y.e + ε := by
  have h := mul_le_mul_of_nonneg_left a.up.loss (t.eu_pos (K := K) N).le
  rw [Desk.e_pair,mul_sub,mul_add,g.energy,g.energy] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7
   have q2 := instNeZeroNatL t
   have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
   have q4 := @instNonemptyProd _ _ qi7 q3
   have q9 := fun (q1 : ¬Wing.e (Wing.low s) (Batch.On.batch f) + Wing.e (Wing.low s) (Batch.On.batch z) ≤ Wing.eu t K N * Desk.e a.y + ε) =>
     have q5 : ((Wing.eu t K N * (Nat.cast (Fintype.card N) * (Nat.cast t.L * ε))) : ℝ) ≤ ε := ((@Gap.loss _ _ qi4 _ _ _ _ _ g qi7) :);
     have q6 : ((Wing.e (Wing.low s) (Batch.On.batch z) + Wing.e (Wing.low s) (Batch.On.batch f) - Wing.eu t K N * Desk.e a.y) : ℝ) ≤ (Wing.eu t K N * (Nat.cast (Fintype.card N) * (Nat.cast t.L * ε))) := (h :);
     have q7 : ((Wing.eu t K N * Desk.e a.y + ε) : ℝ) < (Wing.e (Wing.low s) (Batch.On.batch f) + Wing.e (Wing.low s) (Batch.On.batch z)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 + q6 + q7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

theorem mail :
    t.eu K N * a.rig.y.H a.rig.mail ≤ s.low.e f.batch := by
  rw [←g.energy,←f.desk.H_inj f.inj]
  exact mul_le_mul_of_nonneg_left (a.filler.bound f.signal) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 qi2 _ qi3 qi4
                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos t _ _ qi2 _ _ qi4)
                                                                 have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu t K N)) q5
                                                                 have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps))
                                                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                 have q11 := fun (q1 : ¬0 ≤ Wing.eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2
                                                                   (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                 exact Classical.byContradiction q11))

theorem sensors (i) :
    t.eu K N * a.rig.y.H (a.rig.sensor i) ≤ s.low.e z.batch := by
  rw [←g.energy,←z.desk.H_inj z.inj]
  exact mul_le_mul_of_nonneg_left (a.low.bound z.signal) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2 _ qi3 qi4
                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                              have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos t _ _ qi2 _ _ qi4)
                                                              have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu t K N)) q5
                                                              have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps))
                                                              have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                              have q11 := fun (q1 : ¬0 ≤ Wing.eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2
                                                                (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                              exact Classical.byContradiction q11))

/-- Bid funded by cost of low desk. -/
def bid (hf : f.desk.ht = 0) :
    Bid a.rig (t.eu K N) (t.hu N) (s.q + ε) 10 0 ε (s.low.cost z.batch) where
  M := s.low.e f.batch
  v _ := s.low.e z.batch
  θ := 0
  p _ := s.p
  r _ := 0
  units := ⟨by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 _ qi3 qi4
                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                  (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos t _ _ qi2 _ _ qi4)
                have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu t K N)) q5
                have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps))
                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                have q11 := fun (q1 : ¬0 < Wing.eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 5 q4
                  (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                exact Classical.byContradiction q11), by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                          let q4 := Cash.Proof.pre (Wing.hu t N) 1 Cash.Proof.eps
                                                          have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu t N)) q3 q5
                                                          have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@Wing.hu_pos t _ _ qi2)
                                                          have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu t N)) q9
                                                          have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                          have q15 := fun (q1 : ¬0 < Wing.hu t N) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 6
                                                            (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                                          exact Classical.byContradiction q15), by norm_num, le_rfl⟩
  postage := by change _ * 0 = _; simp
  spread := le_rfl
  prices _ := by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  let q4 := Cash.Proof.pre (Wing.p s) 1 Cash.Proof.eps
                  have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p s)) q5
                  have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6 q7
                  have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (And.right (price s)))
                  have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                  have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                  have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)
                  have q13 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q10 q11 q12) (Cash.L.packD _ _ q9)
                  have q14 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)) Cash.Proof.Kind.ge q13
                  have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                  have q17 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ q15) (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q16
                  have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q19 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                  have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                  have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                  have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                  have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                  have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q23
                  have q25 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                  have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p s)) q24 q25
                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                  have q30 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q4)
                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                  have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                  have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q4)
                  have q37 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q4)
                  have q40 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                  have q41 := Cash.Proof.both _ _ _ _ _ _ _ q18 q40 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                  have q43 := fun (q1 : ¬Wing.p s ≤ 10) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 9⟩) rfl)
                    (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q30) (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q27)) :); have q32 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                    ⟨1, 0, 9⟩ q4)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q20 q31) :); have q36 := (Cash.Proof.hmul _ _ _ _ _ q32 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) :);
                    have q39 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q17 q36 (Cash.Proof.right0 _ _ _ _ _ q37 q38) :); have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q39 q41 :); (Cash.Proof.hfalse q42 :)
                  exact Classical.byContradiction q43)
  mail := a.mail g
  sensors i _ _ _ hs :=
    (mul_le_mul_of_nonneg_left (hs.holds.bound (a.rig.sensor i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1 qi2 _ qi3 qi4 _ _ _
                                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                      have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                        (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos t _ _ qi2 _ _ qi4)
                                                                      have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu t K N)) q5
                                                                      have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps))
                                                                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                      have q11 := fun (q1 : ¬0 ≤ Wing.eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :);
                                                                        have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                      exact Classical.byContradiction q11))).trans (a.sensors g i)
  entropy := by rw [Fintype.sum_unique]; exact a.entropy g
  liquid := by
    rw [Fintype.sum_unique,Wing.cost,Wing.low_q]
    apply (mul_le_mul_of_nonneg_left a.liquid (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   let q4 := Cash.Proof.pre (Wing.hu t N) 1 Cash.Proof.eps
                                                   have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu t N)) q3 q5
                                                   have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@Wing.hu_pos t _ _ qi2)
                                                   have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu t N)) q9
                                                   have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                   have q15 := fun (q1 : ¬0 ≤ Wing.hu t N) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2
                                                     (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                                   exact Classical.byContradiction q15))).trans
    rw [hf,add_zero,g.height]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ qi5 qi6
     have q2 := instNeZeroNatL t
     have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ qi6 q3
     have q7 := fun (q1 : ¬Wing.h (Wing.low s) (Batch.On.batch z) ≤ 0 * Wing.e (Wing.low s) (Batch.On.batch f) + (0 + Wing.p s * Wing.e (Wing.low s) (Batch.On.batch z)) + (Wing.h (Wing.low s) (Batch.On.batch z) - Wing.p s * Wing.e
       (Wing.low s) (Batch.On.batch z))) => have q5 : ((0 * Wing.e (Wing.low s) (Batch.On.batch f) + (0 + Wing.p s * Wing.e (Wing.low s) (Batch.On.batch z)) + (Wing.h (Wing.low s) (Batch.On.batch z) - Wing.p s * Wing.e (Wing.low s)
                                              (Batch.On.batch z))) : ℝ) < (Wing.h (Wing.low s) (Batch.On.batch z)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  free := Or.inr ⟨by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q4 := Cash.Proof.pre (Wing.p s) 1 Cash.Proof.eps
                      have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p s)) q5
                      have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6 q7
                      have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (And.right (price s)))
                      have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                      have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)
                      have q13 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q10 q11 q12) (Cash.L.packD _ _ q9)
                      have q14 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)) Cash.Proof.Kind.ge q13
                      have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 1⟩) (⟨7, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q17 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ q15) (@Cash.Proof.hpos ℝ q3 (⟨7, 0, 1⟩) rfl) q16
                      let q18 := Cash.Proof.pre (Wing.q s) 1 Cash.Proof.eps
                      have q19 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.q s)) q19
                      have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                      have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p s)) q20 q21
                      have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.right (rate s))
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
                      let q26 := Cash.Proof.leaf ⟨1, 0, 1⟩ q4
                      have q27 := @Cash.Proof.aj ℝ q3 q26 (Cash.Proof.leaf ⟨0, 1, 1⟩ q18)
                      have q28 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q23)) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q27)
                      have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q28 (@Cash.Proof.right0 ℝ _ q26 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q26) (@Cash.Proof.aj ℝ _ _ _))
                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      let q32 := Cash.Proof.pre ε 1 Cash.Proof.eps
                      have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                      have q34 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q32)
                      have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q32)) (Cash.Proof.leaf ⟨0, 1, 9⟩ q18)
                      have q36 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q31 q33 q34) q30 q35
                      have q37 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q37
                      have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ ε _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.q s)) (@Cash.Proof.normAtom ℝ _ ε) (@Cash.Proof.ajs ℝ _ _ _)) q38 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                        (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q41 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                      have q42 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q44 := Cash.Proof.both _ _ _ _ _ _ _ q43 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q46 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q47 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                      have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q49 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                      have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
                      have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                      let q55 := Cash.Proof.leaf ⟨1, 0, 1⟩ q32
                      have q56 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q55
                      have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q55) (Cash.Proof.leaf ⟨1, 0, 1⟩ q18)
                      have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q56) q52 q57
                      have q60 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q61 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨7, 0, 1⟩) (⟨0, 5, 0⟩) (⟨0, 3, 1⟩) rfl
                      have q62 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q26
                      let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) q26
                      have q64 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q61 q62) (@Cash.Proof.aj ℝ q3 q63 q55)
                      have q65 := Cash.Proof.both _ _ _ _ _ _ _ q64 q60 (@Cash.Proof.azr ℝ q3 (Cash.Proof.node q63 q55))
                      have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ ε _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ ε _ _ (@Cash.Proof.normAtom ℝ _ ε) q42) (@Cash.Proof.aj ℝ _ _ _))
                        (Gap.small g)
                      have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                      have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q32)
                      have q71 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q67)) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q70)
                      have q72 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q73 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
                      have q74 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q26
                      have q75 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q26)
                      have q76 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q73 q74) q72 q75
                      have q78 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q46 q78 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q81 := fun (q1 : ¬Wing.q s + ε ≤ 10) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3
                        (⟨1, 0, 9⟩) rfl) q36 (Cash.L.negD _ _ 1 q44 (Cash.L.packD _ _ q40)) :); have q51 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q32))
                        (Cash.Proof.leaf ⟨1, 0, 9⟩ q18)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q50 q45) :); have q59 := (Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) q58 :);
                        have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q29 q59 q65 :); have q77 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q66 q71 q76 :);
                        have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q77 q79 :); (Cash.Proof.hfalse q80 :)
                      exact Classical.byContradiction q81), by rw [Rig.test,Fintype.sum_unique]; exact a.free,
    cold_cap (by norm_num) (by intro; (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q4 := Cash.Proof.pre (Wing.p s) 1 Cash.Proof.eps
                                       have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p s)) q5
                                       have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6 q7
                                       have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (And.right (price s)))
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                       have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)
                                       have q13 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q10 q11 q12) (Cash.L.packD _ _ q9)
                                       have q14 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q4)) Cash.Proof.Kind.ge q13
                                       have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q17 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ q15) (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q16
                                       have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q19 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                       have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q22 := Cash.Proof.both _ _ _ _ _ _ _ q21 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                       have q24 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 10) q6 (@Cash.Proof.aj ℝ _ _ _)) q25
                                       have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4))
                                       have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q26 q27
                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                       have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q4)
                                       have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                       have q37 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q4)
                                       have q39 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q4)
                                       have q42 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q43 := Cash.Proof.both _ _ _ _ _ _ _ q18 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q45 := fun (q1 : ¬0 ≤ 10 - Wing.p s) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :); have q33 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3
                                         (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32) (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q29)) :); have q34 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q4)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q20 q33) :); have q38 := (Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl)
                                         (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q37) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q17 q38 (Cash.Proof.right0 _ _ _ _ _ q39 q40) :);
                                         have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q41 q43 :); (Cash.Proof.hfalse q44 :)
                                       exact Classical.byContradiction q45)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1 qi2 _ qi3 qi4
                                                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                  have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos t _ _ qi2 _ _ qi4)
                                                                                  have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu t K N)) q5
                                                                                  have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu t K N) 1 Cash.Proof.eps))
                                                                                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                                  have q11 := fun (q1 : ¬0 ≤ Wing.eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                    have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                                  exact Classical.byContradiction q11))
      (a.mail g) (a.sensors g) le_rfl⟩

set_option maxHeartbeats 4000000 in
/-- Decode lower bound via tying low to filler. -/
theorem income (cz : Cubic v z.signal) (cf : Cubic v f.signal)
    (big : 4 * HR.rad K ≤ exp v)
    (full : f.desk.e = lanes (N × Fin t.L) * log (chest K v).card) :
    s.low.e z.batch ≤ t.eu K N * a.y.H a.Y + 4 := by
  let X := (z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ a.p
  let r := a.y.reveal X
  have decode : r.k.H a.Y = r.k.e :=
    full_signal fun k c =>
      a.decode k (r.kernel.carry.trans c)
        (r.kernel.vanish.carry (c.comp X))
  have lo : a.y.e - a.y.H X ≤ a.y.H a.Y := by
    rw [←r.kernel.e,←decode]
    exact r.holds.bound a.Y
  have nn := (t.eu_pos (K := K) N).le
  have cx : Cubic (v+1) X := by
    unfold X; rw [sub_eq_add_neg]
    exact ((cz.comp _).add (cf.comp _).neg (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := v + 1
                                                let q3 := rexp q2
                                                let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q6 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                let q8 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                                                let q9 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
                                                let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                                let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                have q13 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q12 (@Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8))
                                                have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q2))
                                                have q15 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (@Cash.Proof.normAtom ℝ q5 (rexp v)) q15
                                                let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q18
                                                have q20 := @Cash.Proof.aj ℝ q5 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
                                                have q24 := Cash.Proof.mulL _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj ℝ _ _ _)
                                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
                                                have q28 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                                have q29 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q30 := Cash.Proof.left1 _ _ _ _ _ q29 (@Cash.Proof.azr ℝ q5 q9)
                                                have q31 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                have q33 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q5 q32)
                                                have q34 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q35 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                have q37 := @Cash.Proof.both ℝ _ q7 q11 q36 q32 Cash.Proof.z Cash.Proof.z Cash.Proof.z q34 q35 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q41 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                have q42 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q44 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                have q45 := Cash.L.log2Upper _ _ q42 (Cash.Proof.left1 _ _ _ _ _ q43 q44)
                                                have q46 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                have q47 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
                                                have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                have q50 := Cash.L.posScaleD _ _ _ 1 q41 q49 (Cash.L.packD _ _ q45)
                                                have q51 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q50
                                                have q52 := @Cash.Proof.hpos ℝ q5 (⟨1063470849632879, 0, 49999999⟩) rfl
                                                have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q47 rfl
                                                have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                                have q56 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                have q57 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                have q58 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q59 := Cash.L.log2Lower _ _ q42 (Cash.Proof.left0 _ _ _ _ _ q57 q58)
                                                have q60 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q61 := Cash.Proof.both _ _ _ _ _ _ _ q57 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q62 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
                                                have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ _ _ _)
                                                have q65 := Cash.L.posScaleD _ _ _ 2 q56 q64 (Cash.L.negD _ _ 1 q61 (Cash.L.packD _ _ q59))
                                                have q66 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q67 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q69 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q68 q65)
                                                have q70 := @Cash.Proof.hpos ℝ q5 (⟨1063470799632879, 0, 49999999⟩) rfl
                                                have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                have q72 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q47 rfl
                                                have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                                                have q74 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (⟨1, 0, 0⟩) rfl
                                                have q75 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
                                                have q77 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) q76
                                                let q79 := Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps
                                                let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                let q81 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q11 q80)
                                                have q82 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (@Cash.Proof.normAtom ℝ q5 (log (rexp v)))
                                                have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                                                have q84 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q80
                                                have q85 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q86 := @Cash.Proof.left1 ℝ _ q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q80 Cash.Proof.z q32 q85 (@Cash.Proof.azr ℝ q5 q32)
                                                have q87 := Cash.Proof.both _ _ _ _ _ _ _ q43 q86 (@Cash.Proof.azl ℝ q5 q32)
                                                have q88 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q42 q82 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q83 q84 q87
                                                have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q90 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) q89 q90
                                                have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (And.left (Cash.L.Rules.exp v))
                                                have q93 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q12 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q92))
                                                have q94 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q95 := Cash.Proof.both _ _ _ _ _ _ _ q35 q94 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q96 := Cash.Proof.both _ _ _ _ _ _ _ q60 q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q98 := fun (q78 : Cash.L.D q81 3) => Cash.L.orClash _ _ _ _ q88 q93 (Cash.L.negD _ _ _ q96 q78)
                                                have q99 := @Cash.L.unpackD ℝ q5 q81 Cash.Proof.Kind.eq (Cash.L.refute _ _ q98)
                                                have q100 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ q36 _ (@Cash.Proof.normAdd ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normOne ℝ _)
                                                  (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ q7 q36 (@Cash.Proof.normAtom ℝ q5 (log q3)) q34) (@Cash.Proof.left0 ℝ _ _ _ q36 _ _ (@Cash.Proof.aj ℝ _ _ q36)
                                                  (@Cash.Proof.aj ℝ _ _ _))) (And.right (Cash.L.Rules.exp q2))
                                                have q101 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre v 1 Cash.Proof.eps)
                                                have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
                                                have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) (@Eq.refl Bool true)
                                                have q105 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7
                                                let q106 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7
                                                have q107 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7 q106 q103 q104 q105
                                                have q108 := @Cash.Proof.aj ℝ q5 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps))
                                                have q109 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q100)) (Cash.Proof.mulL _ _ _ _ _ _ q107 q102 q108)
                                                have q110 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normNeg ℝ _ _ q80 _ (@Cash.Proof.normAtom ℝ q5 (log
                                                  (rexp v))) q94) (@Cash.Proof.aj ℝ _ _ _)) (And.right (Cash.L.Rules.exp v))
                                                have q111 := Cash.Proof.hadd _ _ _ _ _ q109 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q110)) (@Cash.Proof.left1 ℝ _ q106 _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q106 _))
                                                have q112 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q99 q111 (@Cash.Proof.both ℝ _ _ _ q106 _ _ q11 _ (@Cash.Proof.ajs ℝ _ _ q106) (@Cash.Proof.left1 ℝ _ q11 q80 _ _ q11 q94
                                                  (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.aj ℝ _ _ q11))
                                                have q113 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q7 q66 (@Cash.Proof.azl ℝ q5 q7)
                                                have q114 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q7 Cash.Proof.z q7 q113 q43 (@Cash.Proof.azr ℝ q5 q7)
                                                have q115 := Cash.Proof.right0 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q5 q7 q11)
                                                have q116 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q77 q112 q115
                                                have q117 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q118 := Cash.Proof.both _ _ _ _ _ _ _ q31 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q120 := fun (q1 : ¬rexp v + rexp v ≤ q3) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q19 q20) (Cash.Proof.negLE _ _ _ q1) :);
                                                  have q25 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q24 (Cash.L.packD _ _ q21) :); have q27 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl)
                                                  (Cash.Proof.mulL _ _ _ _ _ _ q12 q26 q20) q25 :); have q39 := (fun (q4 : Cash.L.D (Cash.Proof.node q7 q11) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                  (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q28 q30 q33 _ 1 _ 6 q13 (Cash.L.packD _ _ q14) q27 (Cash.L.negD _ _ _ q37 q4) (@Eq.refl Bool true) :); have q40 := (@Cash.L.unpackD ℝ q5
                                                  (Cash.Proof.node q36 q32) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q37 (Cash.L.refute _ _ q39)) :); have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q116 q118 :);
                                                  (Cash.Proof.hfalse q119 :)
                                                exact Classical.byContradiction q120))).comp _
  have b : 4 * HR.rad K ≤ exp (v+1) := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2 _ _ _
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                           let q3 := rexp (v + 1)
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q6 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                           let q7 := Cash.Proof.leaf ⟨4, 0, 0⟩ q6
                                           let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                           let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                           let q10 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                           let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                           let q12 := Cash.Proof.node q9 q11
                                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                           let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                           have q15 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q13 (@Cash.L.topD ℝ q5 q14)
                                           have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v + 1)))
                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                           have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) q17
                                           let q19 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                           have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q20
                                           have q22 := @Cash.Proof.aj ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                                           have q24 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
                                           have q26 := Cash.Proof.mulL _ _ _ _ _ _ q24 q25 (@Cash.Proof.aj ℝ _ q14 _)
                                           have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q19) rfl
                                           have q33 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                           have q34 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q35 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q36 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have q37 := Cash.L.log2Upper _ _ q34 (Cash.Proof.left1 _ _ _ _ _ q35 q36)
                                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q39 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q39 rfl
                                           have q41 := Cash.Proof.mulL _ _ _ _ _ _ q38 q40 (@Cash.Proof.aj ℝ _ _ _)
                                           have q42 := Cash.L.posScaleD _ _ _ 1 q33 q41 (Cash.L.packD _ _ q37)
                                           have q43 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q42
                                           have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) q39 rfl
                                           have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
                                           have q47 := Cash.Proof.hmul _ _ _ _ _ q43 (@Cash.Proof.hpos ℝ q5 (⟨69314719, 0, 0⟩) rfl) q46
                                           let q49 := Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps
                                           let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                           let q51 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q50
                                           let q52 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                                           have q53 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q54 := Cash.Proof.left0 _ _ _ _ _ q53 (@Cash.Proof.azl ℝ q5 q7)
                                           have q56 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q57 := Cash.Proof.left0 _ _ _ _ _ q56 (@Cash.Proof.azl ℝ q5 q14)
                                           have q58 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                           have q59 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q60 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q62 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q63 := Cash.Proof.both _ _ _ _ _ _ _ q56 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q59)
                                             (@Cash.Proof.ajs ℝ _ q14 _)) (@HR.one_le_rad _ _ qi2)
                                           have q65 := Cash.L.negD _ _ 6 q61 (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q64))
                                           have q67 := fun (q55 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q14) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q57
                                             (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q55 q58 q65 (@Cash.L.topD ℝ _ _) rfl
                                           have q68 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q13 (Cash.L.refute _ _ q67)
                                           have q69 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
                                           have q70 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q71 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q73 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                           have q74 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 4, 0⟩ q6)
                                           have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (Cash.Proof.normNeg _ _ _ q18 q73) q74
                                           have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 big
                                           have q77 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (@Cash.Proof.normAtom ℝ q5 (log (rexp v)))
                                           have q78 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q79 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) Cash.Proof.z q9 q78 (@Cash.Proof.azl ℝ q5 q9)
                                           have q80 := @Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q81 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q84 := fun (q48 : Cash.L.D q51 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q77 q54 q79 _ _ 6 1 q68 q69 (Cash.L.negD _ _ 5 q72
                                             (Cash.L.packD _ _ q76)) (Cash.L.negD _ _ _ q82 q48) (@Eq.refl Bool true)
                                           have q85 := @Cash.L.unpackD ℝ q5 q51 Cash.Proof.Kind.ge (Cash.L.refute _ _ q84)
                                           have q86 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q85 (@Cash.Proof.both ℝ _ _ _ _ q50 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ q50) (@Cash.Proof.aj ℝ _ _ _))
                                           have q87 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                           have q88 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q89 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q90 := Cash.L.log2Lower _ _ q34 (Cash.Proof.left0 _ _ _ _ _ q88 q89)
                                           have q91 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q92 := Cash.Proof.both _ _ _ _ _ _ _ q88 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q93 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q39 rfl
                                           have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
                                           have q96 := Cash.L.posScaleD _ _ _ 2 q87 q95 (Cash.L.negD _ _ 1 q92 (Cash.L.packD _ _ q90))
                                           have q97 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q98 := Cash.Proof.both _ _ _ _ _ _ _ q59 q97 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q99 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q98 q96)
                                           have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q101 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) q39 rfl
                                           have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
                                           have q103 := Cash.Proof.hmul _ _ _ _ _ q99 (@Cash.Proof.hpos ℝ q5 (⟨69314718, 0, 0⟩) rfl) q102
                                           let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                                           have q105 := @Cash.Proof.ajs ℝ q5 q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                           have q106 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 v) (@Cash.Proof.normOne ℝ q5) q105
                                           have q107 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                           have q109 := @Cash.Proof.normNeg ℝ _ (log q3) q108 q11 (@Cash.Proof.normAtom ℝ q5 (log q3)) q107
                                           have q110 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q11 q104)
                                           have q111 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q104 q11) q110
                                           have q112 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q106 q109 q111) (And.right (Cash.L.Rules.exp (v + 1)))
                                           have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) (@Eq.refl Bool true)
                                           have q115 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre v 1 Cash.Proof.eps)
                                           have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
                                           let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                                           have q118 := @Cash.Proof.mulL ℝ _ q11 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q108 q117 (Cash.Proof.node q108 q117) q114 q116 (@Cash.Proof.aj ℝ q5 q108 q117)
                                           have q119 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q108 q117)
                                           have q120 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q112)) (Cash.Proof.mulL _ _ _ _ _ _ q113 q118 q119)
                                           have q121 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ v _ q104 _ _ (@Cash.Proof.normAtom ℝ q5 v) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log
                                             (rexp v))) q80) (@Cash.Proof.ajs ℝ _ q104 _)) (And.right (Cash.L.Rules.exp v))
                                           have q122 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q123 := Cash.Proof.both _ _ _ _ _ _ _ q78 q122 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q124 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q117) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q123 (Cash.L.packD _ _ q121))
                                           have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q49) rfl
                                           have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                           have q127 := Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@Cash.Proof.aj ℝ _ _ q104)
                                           have q128 := Cash.Proof.hadd _ _ _ _ _ q120 (Cash.Proof.heqMul _ _ _ q124 q127) (@Cash.Proof.both ℝ _ _ _ _ q104 _ q108 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q108 q117 q104 _ q108
                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q108)) (@Cash.Proof.aj ℝ _ _ q108))
                                           have q129 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
                                           have q130 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                           have q131 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q108
                                           have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)) (Cash.Proof.node (Cash.Proof.leaf ⟨100000000, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q108)
                                           have q133 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q129 q130) q131 q132
                                           have q134 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q103 q128 q133
                                           have q135 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 69314719, 0⟩) rfl
                                           have q136 := Cash.Proof.both _ _ _ _ _ _ _ q135 q80 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q137 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
                                           have q138 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q108 (Cash.Proof.leaf
                                             ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q108 q137 (@Cash.Proof.azl ℝ q5 q108)
                                           have q139 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.aj ℝ q5 q50 q108)
                                           have q140 := Cash.Proof.both _ _ _ _ _ _ _ q136 q139 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q50 q108))
                                           have q141 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q86 q134 q140
                                           have q142 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q143 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q144 := Cash.Proof.both _ _ _ _ _ _ _ q142 q143 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q146 := fun (q1 : ¬4 * HR.rad K ≤ q3) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q21 q22) (Cash.Proof.negLE _ _ _ q1) :);
                                             have q27 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q26 (Cash.L.packD _ _ q23) :); have q29 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl)
                                             (Cash.Proof.mulL _ _ _ _ _ _ q13 q28 q22) q27 :); have q31 := (fun (q4 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7)
                                             (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q7))
                                             (@Cash.Proof.left1 ℝ _ q9 q11 _ _ q9 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ 1 _ _ q15 (Cash.L.packD _ _ q16) q29 q4 rfl :);
                                             have q32 := (@Cash.L.unpackD ℝ q5 q12 Cash.Proof.Kind.gt (Cash.L.refute _ _ q31) :); have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q141 q144 :); (Cash.Proof.hfalse q145 :)
                                           exact Classical.byContradiction q146)
  have loss : t.eu K N * a.y.H X ≤ v - rdLog K/2 + 2 := by
    apply (mul_le_mul_of_nonneg_left (cx.cap a.y b) nn).trans
    rw [g.mass]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _
     let q2 := rdLog K
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q5 := rexp (v + 1)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := q5⁻¹
     let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q10 := Cash.Proof.pre (HR.rad K) 1 q9
     let q11 := Cash.Proof.leaf ⟨4, 0, 0⟩ q10
     let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q14 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q15 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q11 q14 (@Cash.Proof.azl ℝ q7 q11)
     have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q17
     let q19 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q19) rfl
     have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q18 q20
     have q22 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q2 2) q21) q22
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q23 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     let q25 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q25) rfl
     have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q26
     have q28 := @Cash.Proof.preL ℝ _ (HR.rad K) Cash.Proof.eps q9 q9 1 (@Cash.Proof.epsL ℝ q7 q9)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q28 (@Eq.refl Bool true)
     let q30 := Cash.Proof.leaf ⟨4, 0, 0⟩ q25
     have q31 := @Cash.Proof.normMul ℝ _ (4 * HR.rad K) q8 q30 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q11 q27 (@Cash.Proof.normAtom ℝ q7 q8) q29
     have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (4 * HR.rad K) q5) q31
     have q33 := Cash.Proof.normAdd _ _ _ _ _ q24 q32 (@Cash.Proof.left1 ℝ _ _ _ q11 _ _ (@Cash.Proof.ajs ℝ _ _ q11) (@Cash.Proof.aj ℝ _ _ _))
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ v _ _ _ _ (@Cash.Proof.normAtom ℝ _ v) q23 (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     have q35 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q37 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q39 := Cash.Proof.both _ _ _ _ _ _ _ q38 q35 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q40 := @Cash.Proof.left1 ℝ _ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) Cash.Proof.z q11 q35 (@Cash.Proof.azr ℝ q7 q11)
     have q41 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11
     have q42 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q44 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q42 q37 q43) q40 q41
     have q45 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q34 q39) q44
     have q47 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q14 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q49 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
     have q54 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q53 (@Cash.L.topD ℝ _ _)
     let q59 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
     let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
     let q61 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     let q63 := Cash.Proof.node q60 q62
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q25) rfl
     let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q67 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q7 q66)
     have q68 := @Cash.Proof.cLeaf ℝ q7 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q49 q68 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q70 := @Cash.Proof.cLeaf ℝ q7 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := Cash.Proof.both _ _ _ _ _ _ _ q14 q70 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q66 _ _ (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q49) (@Cash.Proof.ajs ℝ _ q66 _))
       (@HR.one_le_rad _ _ qi2)
     have q73 := Cash.L.negD _ _ 6 q69 (Cash.L.negD _ _ 5 q71 (Cash.L.packD _ _ q72))
     have q75 := fun (q65 : Cash.L.D q66 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q66) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q67 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q65 q16 q73
       (@Cash.L.topD ℝ _ _) rfl
     have q76 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q64 (Cash.L.refute _ _ q75)
     have q77 := @Cash.Proof.cLeaf ℝ q7 q25 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.normNeg _ _ _ q27 q77) (@Cash.Proof.ajs ℝ _ _ _)
     have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 b
     have q80 := @Cash.Proof.cLeaf ℝ q7 q25 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     let q81 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q82 := @Cash.Proof.cLeaf ℝ q7 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 q82 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q25) rfl
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q81) rfl
     have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ q66 _)
     have q87 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q86 (Cash.L.negD _ _ 5 q83 (Cash.L.packD _ _ q79))
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q81) rfl
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q64 q88 (@Cash.Proof.aj ℝ _ q30 _)
     have q90 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q89 q87
     have q91 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (log q5))
     have q92 := @Cash.Proof.cLeaf ℝ q7 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q93 := Cash.Proof.left1 _ _ _ _ _ q92 (@Cash.Proof.azr ℝ q7 q30)
     have q94 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     have q96 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q7 q95)
     have q97 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
     have q98 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.cLeaf ℝ q7 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q100 := @Cash.Proof.both ℝ _ q60 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q102 := fun (q58 : Cash.L.D q63 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q91 q93 q96 _ _ _ 1 q76 q97 q90 (Cash.L.negD _ _ _ q100 q58) (@Eq.refl Bool true)
     have q103 := @Cash.L.unpackD ℝ q7 q63 Cash.Proof.Kind.ge (Cash.L.refute _ _ q102)
     let q105 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
     let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     let q107 := Cash.Proof.node q13 (Cash.Proof.node q106 q62)
     have q108 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q8)) (@Cash.Proof.normAtom ℝ q7 (log q5⁻¹))
     let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q110 := @Cash.Proof.cLeaf ℝ q7 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q110 q99 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q112 := @Cash.Proof.left1 ℝ _ q13 (Cash.Proof.node q106 q62) (Cash.Proof.node q109 q95) Cash.Proof.z q13 q111 (@Cash.Proof.azr ℝ q7 q13)
     have q113 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q30) q108 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q29 (@Cash.Proof.ajs ℝ q7 q95 q109) q112
     let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q118 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
     have q125 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v + 1)))
     have q127 := fun (q123 : q5 ≤ 0) => have q124 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ q7 q5) q82)
       (@Cash.Proof.azl ℝ _ _)) q123 :); have q126 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q124) (Cash.L.negD _ _ 1 q82 (Cash.L.packD _ _ q125)) :); (Cash.L.botD _ q126 :)
     have q128 := fun (q117 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => have q122 := (fun (q119 : 0 < q8) => have q120 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q119 :); have q121 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q120) q117 :); (Cash.L.botD _ q121 :) :);
       (Or.elim (And.left q118) q122 q127 :)
     have q130 := fun (q114 : Cash.L.D q115 6) => Cash.L.Product.conflict _ _ _ q116 _ _ _ (Cash.L.refute _ _ q75) (Cash.L.refute _ _ q128) q114 (@Eq.refl Bool true)
     have q131 := @Cash.L.weaken ℝ _ q115 1 3 rfl (Cash.L.refute _ _ q130)
     have q132 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q53 q131
     have q133 := fun (q104 : Cash.L.D q107 3) => Cash.L.orClash _ _ _ _ q113 q132 q104
     have q134 := @Cash.L.unpackD ℝ q7 q107 Cash.Proof.Kind.eq (Cash.L.refute _ _ q133)
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) (@Eq.refl Bool true)
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q105) rfl
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q61) (@Eq.refl Bool true)
     have q138 := @Cash.Proof.mulL ℝ _ q106 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q109 q95 (Cash.Proof.node q109 q95) q136 q137 (@Cash.Proof.aj ℝ q7 q109 q95)
     have q139 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.node q109 q95)
     have q140 := Cash.Proof.heqMul _ _ _ q134 (Cash.Proof.mulL _ _ _ _ _ _ q135 q138 q139)
     have q141 := Cash.Proof.hadd _ _ _ _ _ q103 q140 (@Cash.Proof.both ℝ _ q60 q62 _ _ _ q109 _ (@Cash.Proof.aj ℝ _ q60 _) (@Cash.Proof.right1 ℝ _ q109 q95 q62 _ q109 q99 (@Cash.Proof.azr ℝ _ q109)) (@Cash.Proof.aj ℝ _ _ q109))
     have q142 := @Cash.Proof.cLeaf ℝ q7 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5⁻¹)) q142
     have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q98
     have q145 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q106
     have q146 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q144 q143 q145) (And.right (And.right (Cash.L.Rules.inv q5)))
     have q147 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ q106 q60 q109 _ _ _ q94 q110 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q146)
     have q148 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q60 q109) Cash.Proof.Kind.eq q147
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) (@Eq.refl Bool true)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q105) rfl
     have q151 := @Cash.Proof.mulL ℝ _ q60 q109 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q106 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q106) q149 q150 q145
     have q152 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q141 (Cash.Proof.heqMul _ _ _ q148 q151) (@Cash.Proof.both ℝ _ _ q109 _ q106 _ _ _ (@Cash.Proof.left0 ℝ _ q60 _ _ _ _ q98 (@Cash.Proof.azl ℝ _ _)) q142 (@Cash.Proof.azr ℝ _ _))
     have q153 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q155 := fun (q1 : ¬v + 1 - q2 / 2 + 4 * HR.rad K / q5 ≤ v - q2 / 2 + 2) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q52 := (Cash.L.negD _ _ 2 q51 (Cash.L.negD _ _ 1 q48
       (Cash.L.packD _ _ q46)) :); have q56 := (fun (q6 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q15
       (@Cash.Proof.azr ℝ q7 q13) _ 1 1 _ q54 q16 q52 q6 (@Eq.refl Bool true) :); have q57 := (@Cash.L.unpackD ℝ q7 q13 Cash.Proof.Kind.gt (Cash.L.refute _ _ q56) :);
       have q154 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q57 q152 q153 :); (Cash.Proof.hfalse q154 :)
     exact Classical.byContradiction q155)
  have orig : v - rdLog K/2 - 1 ≤ s.low.e f.batch := by
    have i : dimℚ K * (v - rdLog K/2 - 1) ≤ log (chest K v).card := by
      have d : 4 * HR.rad K / exp v ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 _ _ _
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               let q5 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                               let q6 := Cash.Proof.leaf ⟨4, 0, 0⟩ q5
                                               let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                               let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                               let q9 := Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps
                                               let q10 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                                               have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q4 q6)
                                               have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                               let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                               have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q17 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q4 q15)
                                               have q18 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                               have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q20 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q22 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q23 := Cash.Proof.both _ _ _ _ _ _ _ q16 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q15 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q19)
                                                 (@Cash.Proof.ajs ℝ _ q15 _)) (@HR.one_le_rad _ _ qi2)
                                               have q25 := Cash.L.negD _ _ 6 q21 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q24))
                                               have q27 := fun (q14 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q17
                                                 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q14 q18 q25 (@Cash.L.topD ℝ _ _) rfl
                                               have q28 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q13 (Cash.L.refute _ _ q27)
                                               let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                               have q30 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q31 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                               have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q33 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                               have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q33
                                               have q35 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               have q36 := @Cash.Proof.aj ℝ q4 q29 (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                                               have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) (Cash.Proof.normNeg _ _ _ q34 q35) q36
                                               have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 big
                                               have q40 := fun (q3 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6)
                                                 (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q12 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                                                 (@Cash.Proof.azr ℝ _ q8)) _ _ 6 _ q28 (@Cash.L.topD ℝ q4 q29) (Cash.L.negD _ _ 5 q32 (Cash.L.packD _ _ q38)) q3 rfl
                                               have q41 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q42 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                               have q45 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q44 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q43 (Cash.L.refute _ _ q40))
                                               let q47 := Cash.Proof.pre (rexp v)⁻¹ 1 Cash.Proof.eps
                                               let q48 := Cash.Proof.pre (HR.rad K) 1 q47
                                               let q49 := Cash.Proof.leaf ⟨4, 0, 0⟩ q48
                                               let q50 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
                                               let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                               have q52 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q49 q16 (@Cash.Proof.azl ℝ q4 q49)
                                               have q53 := @Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) (rexp v)
                                               have q54 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q47)
                                               have q55 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q54 rfl
                                               have q56 := @Cash.Proof.normMul ℝ _ (4 * HR.rad K) ((rexp v)⁻¹) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q49 q34 (@Cash.Proof.normAtom ℝ q4 ((rexp v)⁻¹)) q55
                                               have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q19
                                               have q58 := @Cash.Proof.ajs ℝ q4 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have q59 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q53 q56) q57 q58
                                               have q61 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               let q62 := Cash.Proof.leaf ⟨0, 4, 0⟩ q48
                                               have q63 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q61
                                                 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q64 := @Cash.Proof.cLeaf ℝ q4 q48 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                               have q65 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q19 q64
                                                 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q48) (@Eq.refl Bool true)
                                               let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                               have q69 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q67 (@Cash.L.topD ℝ q4 q68)
                                               let q74 := Cash.Proof.pre (log (rexp v)⁻¹) 1 Cash.Proof.eps
                                               let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
                                               let q76 := Cash.Proof.node q51 q75
                                               let q77 := Cash.Proof.node q76 q44
                                               have q78 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ q29 _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) (@Cash.Proof.normAtom ℝ q4 (rexp v)) (@Cash.Proof.normAtom ℝ q4 ((rexp v)⁻¹)))
                                                 (@Cash.Proof.normAtom ℝ q4 (log (rexp v)⁻¹))
                                               let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                               have q80 := @Cash.Proof.cLeaf ℝ q4 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q81 := Cash.Proof.left1 _ _ _ _ _ q80 (@Cash.Proof.azr ℝ q4 q51)
                                               have q82 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q83 := @Cash.Proof.both ℝ _ q76 q44 q79 q8 q51 Cash.Proof.z q51 q81 q82 (@Cash.Proof.azr ℝ q4 q51)
                                               have q84 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q78 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q49) q55 (@Cash.Proof.ajs ℝ q4 q8 q79) q83
                                               have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                               have q88 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp v)))
                                               have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) q30
                                               have q95 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                               have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q94 q95
                                               have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) q98 (@Cash.Proof.azr ℝ q4 q29)
                                               have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (And.left (Cash.L.Rules.exp v))
                                               have q102 := fun (q93 : rexp v ≤ 0) => have q97 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q93 :); have q101 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q97) (Cash.L.negD _ _ 1 q30
                                                 (Cash.L.packD _ _ q100)) :); (Cash.L.botD _ q101 :)
                                               have q103 := fun (q87 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) 6) => have q92 := (fun (q89 : 0 < (rexp v)⁻¹) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                 (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((rexp v)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                 (@Cash.Proof.azr ℝ _ _)) q89 :); have q91 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q90) q87 :); (Cash.L.botD _ q91 :) :); (Or.elim (And.left q88) q92 q102 :)
                                               have q105 := fun (q85 : Cash.L.D q68 6) => Cash.L.Product.conflict _ _ _ q86 _ _ _ (Cash.L.refute _ _ q27) (Cash.L.refute _ _ q103) q85 (@Eq.refl Bool true)
                                               have q106 := @Cash.L.weaken ℝ _ q68 1 3 rfl (Cash.L.refute _ _ q105)
                                               have q107 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q67 q106
                                               have q108 := fun (q73 : Cash.L.D q77 3) => Cash.L.orClash _ _ _ _ q84 q107 q73
                                               have q109 := @Cash.L.unpackD ℝ q4 q77 Cash.Proof.Kind.eq (Cash.L.refute _ _ q108)
                                               have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                               have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) (@Eq.refl Bool true)
                                               have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q74) rfl
                                               let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                               have q114 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ q4 q113 q79)
                                               have q115 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q113 q79) q8
                                               have q116 := Cash.Proof.heqMul _ _ _ q109 (Cash.Proof.mulL _ _ _ _ _ _ q114 q110 q115)
                                               have q118 := And.right (And.right (Cash.L.Rules.inv (rexp v)))
                                               have q119 := @Cash.Proof.cLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp v)⁻¹)) q119
                                               have q121 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp v))) q121
                                               have q123 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q75
                                               have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q122 q120 q123) q118
                                               have q125 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q75 _ q79 _ _ _ _ q80 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q124)
                                               have q126 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) Cash.Proof.Kind.eq q125
                                               have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q74) rfl
                                               have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                               have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj ℝ _ q75 _)
                                               have q132 := fun (q1 : ¬4 * HR.rad K / rexp v ≤ 1) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (Cash.Proof.negLE _ _ _ q1) :); have q66 := (Cash.L.negD _ _ 2 q65
                                                 (Cash.L.negD _ _ 1 q63 (Cash.L.packD _ _ q60)) :); have q71 := (fun (q46 : Cash.L.D q51 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q49)
                                                 (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q52 (@Cash.Proof.azr ℝ q4 q51) _ 1 1 _ q69 q18 q66 q46 (@Eq.refl Bool true) :); have q72 := (@Cash.L.unpackD ℝ q4 q51 Cash.Proof.Kind.gt
                                                 (Cash.L.refute _ _ q71) :); have q117 := (Cash.Proof.hadd _ _ _ _ _ q72 q116 (@Cash.Proof.right0 ℝ _ _ q8 q51 q79 _ (@Cash.Proof.right0 ℝ _ q113 q79 q51 _ q79 (@Cash.Proof.cLeaf ℝ _ q50 _ _
                                                 (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q79)) (@Cash.Proof.aj ℝ _ q79 q8)) :); have q130 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q117 (Cash.Proof.heqMul _ _ _ q126 q129)
                                                 (@Cash.Proof.both ℝ _ q79 q8 q75 _ _ _ _ q119 (@Cash.Proof.aj ℝ _ q8 _) (@Cash.Proof.azl ℝ _ _)) :); have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q130
                                                 (@Cash.Proof.both ℝ _ q44 _ q8 _ _ _ _ q82 q121 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q131 :)
                                               exact Classical.byContradiction q132)
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _ _
       have q2 := @NumberField.to_charZero _ _ qi2
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q8 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (log (Nat.cast (Finset.card (chest K v))) - Nat.cast (finrank ℚ K) * (v - rdLog K / 2))
       have q11 := fun (q1 : ¬Nat.cast (finrank ℚ K) * (v - rdLog K / 2 - 1) ≤ log (Nat.cast (Finset.card (chest K v)))) => have q4 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi2) :);
         have q6 : ((|log (Nat.cast (Finset.card (chest K v))) - Nat.cast (finrank ℚ K) * (v - rdLog K / 2)|) : ℝ) ≤ (Nat.cast (finrank ℚ K) * (4 * HR.rad K / rexp v)) := ((And.right (@chest_exp _ _ qi2 _ big)) :);
         have q7 : ((log (Nat.cast (Finset.card (chest K v)))) : ℝ) < (Nat.cast (finrank ℚ K) * (v - rdLog K / 2 - 1)) := ((not_le.mp q1) :);
         have q9 : ((-(log (Nat.cast (Finset.card (chest K v))) - Nat.cast (finrank ℚ K) * (v - rdLog K / 2))) : ℝ) ≤ (|log (Nat.cast (Finset.card (chest K v))) - Nat.cast (finrank ℚ K) * (v - rdLog K / 2)|) := ((And.left (And.right
         (And.right q8))) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q4))) (sub_nonneg.mpr d)) + q6 + q7 + q9 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q11)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left i (lane_pos (N × Fin t.L)).le) nn
    rwa [g.mass,←full,g.energy] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7
   have q2 := instNeZeroNatL t
   have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
   have q4 := @instNonemptyProd _ _ qi7 q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q7 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q8 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q7 lo nn
   have q11 := @entropy _ _ qi2 _ _ _ _ qi4 _ qi5 _ _ D _ v ι _ z f a qi7 g
   have q14 := fun (q1 : ¬Wing.e (Wing.low s) (Batch.On.batch z) ≤ Wing.eu t K N * Desk.H a.y a.Y + 4) => have q6 : (ε : ℝ) ≤ 1 := ((Gap.small g) :);
     have q9 : ((Wing.eu t K N * (Desk.e a.y - Desk.H a.y X)) : ℝ) ≤ (Wing.eu t K N * Desk.H a.y a.Y) := (q8 :); have q10 : ((Wing.eu t K N * Desk.H a.y a.Y + 4) : ℝ) < (Wing.e (Wing.low s) (Batch.On.batch z)) := ((not_le.mp q1) :);
     have q12 : ((Wing.e (Wing.low s) (Batch.On.batch f) + Wing.e (Wing.low s) (Batch.On.batch z)) : ℝ) ≤ (Wing.eu t K N * Desk.e a.y + ε) := (q11 :); (lt_irrefl _ (by linear_combination q6 + loss + q9 + orig + q10 + q12 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q14)

/-- Recover the low wing. -/
theorem recover [Spectrum.WAPI] [IsGalois ℚ K] (fz : s.low.Fly ι v z.batch)
    (hf : f.desk.ht = 0) (j : Swap x.desk x.signal a.rig) (i : Unit) :
    ∃ l ∈ s.low.lot P ι v,
      l.x ≤ (a.bid g hf).credit i (j.shot i) + ε ∧
      l.d ≤ s.low.deficit v z.batch + t.gain x a.rig + ε := by
  let Y := a.rig.sensor i ∘ Prod.snd (α := x.α)
  have m : Mark ι s.low.high s.low.m (j.shot i).pre Y :=
    fz.marked.holds (a.low.comp (j.standby i).holds)
  have c : Cubic v Y := fz.cubic.comp (Prod.fst ∘ a.p ∘ Prod.snd)
  obtain ⟨u,fu,e,h⟩ := Wing.cash_out m c (j.shot i).reveal g.pos
  rw [←g.eu] at e
  rw [←g.hu] at h
  change s.low.e u = t.eu K N * (j.shot i).e at e
  change s.low.h u ≤ t.hu N * (j.shot i).r + ε at h
  refine ⟨_,⟨u,fu,rfl⟩,?_,?_⟩
  · change s.low.cost u ≤ _
    rw [Wing.cost,e,s.low_q,Bid.credit,zero_mul,add_zero]
    change _ ≤ _ - s.p * _ - 0 + ε
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _
     let q2 := Wing.p s * (Wing.eu t K N * Shot.e (Swap.shot j i))
     have q5 := fun (q1 : ¬Wing.h (Wing.low s) u - q2 ≤ Wing.hu t N * Shot.r (Swap.shot j i) - q2 - 0 + ε) => have q3 : ((Wing.hu t N * Shot.r (Swap.shot j i) - q2 - 0 + ε) : ℝ) < (Wing.h (Wing.low s) u - q2) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination h + q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)
  · have loss := (a.bid g hf).cap j (t.gain_eq x a.rig) i
    unfold Bid.loss at loss
    change s.low.e z.batch - _ ≤ _ at loss
    change s.low.deficit v u ≤ _
    unfold Wing.deficit
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 _ _
     have q2 := instNeZeroNatL t
     have q3 := @instNonemptyOfInhabited (Fin t.L) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ qi7 q3
     have q7 := fun (q1 : ¬Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) u ≤ Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) (Batch.On.batch z) + Wing.gain t x (rig a) + ε) =>
       have q5 : ((Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) (Batch.On.batch z) + Wing.gain t x (rig a) + ε) : ℝ) < (Wing.fuel (Wing.low s) K v - Wing.e (Wing.low s) u) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (-(1)) * e + q5 + loss : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)

end Seeder

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
