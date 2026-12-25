-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Bid
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Staining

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

variable {I V : Type} [Fintype N] [Nonempty N]
variable [Laws P] {ι : K →+* F}

namespace Wing

variable (t : Wing) (x : Batch.On P K N) (g : Rig P (N → 𝓞 K) I V)

/-- Gain in the high entropy units. -/
def gain :=
  t.eu K N * combine x.desk x.signal g.y g.Y - t.e x.batch

theorem gain_eq :
    t.eu K N * combine x.desk x.signal g.y g.Y =
    t.eu K N * x.desk.e + t.gain x g := by rw [gain,energy]; ring

theorem gain_nonneg : 0 ≤ t.gain x g := by
  rw [gain,←energy,←x.desk.H_inj x.inj]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (combine.left ..) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 qi2 qi3 qi4 _
                                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                         have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                           (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@eu_pos t _ _ qi2 _ _ qi4)
                                                                         have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (eu t K N)) q5
                                                                         have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps))
                                                                         have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                         have q11 := fun (q1 : ¬0 ≤ eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2
                                                                           (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                         exact Classical.byContradiction q11)))

theorem gain_lower :
    t.eu K N * g.y.H g.Y ≤ t.e x.batch + t.gain x g := by
  rw [←energy,←gain_eq]
  exact mul_le_mul_of_nonneg_left (combine.right ..) (by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 qi3 qi4 _
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@eu_pos t _ _ qi2 _ _ qi4)
                                                          have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (eu t K N)) q5
                                                          have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps))
                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                          have q11 := fun (q1 : ¬0 ≤ eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2
                                                            (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                          exact Classical.byContradiction q11))

variable [Spectrum.WAPI] [IsGalois ℚ K]
variable {t x g} {w : ℝ} (h : t.Fly ι w x.batch)
include h


theorem step [Fintype I] {q D L E C v w'}
    (s : Swap x.desk x.signal g)
    (b : Bid g (t.eu K N) (t.hu N) q D L E C)
    (tag : Mark ι t.high t.m g.y g.Y)
    (cube : Cubic v g.Y) (fits : exp w + exp v ≤ exp w')
    {ε : ℝ} (p : 0 < ε) :
    ∃ z : Batch P K,
      t.Fly ι w' z ∧
      t.e z = t.e x.batch + t.gain x g ∧
      t.cost z + ∑ i, b.credit i (s.shot i) ≤
      t.cost x.batch + C + (q - t.q) * t.gain x g + D*E + L*(t.gain x g + E) + ε := by
  have mx : Mark ι t.high t.m x.desk x.signal := h.marked
  have cx : Cubic w x.signal := h.cubic
  obtain ⟨z,o,e,c⟩ := cash_out (mx.joined tag) (cx.joined cube fits) s.sum p
  rw [←combine,t.gain_eq,energy] at e
  have a := b.payout s (t.gain_eq x g)
  rw [height] at a
  refine ⟨z,o,e,?_⟩
  rw [cost,e,cost]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6 qqi7 _ _ qqi8
   have qq4 := fun (qq1 : ¬Wing.h t z - Wing.q t * (Wing.e t (Batch.On.batch x) + gain t x g) + ∑ i, Bid.credit b i (Swap.shot s i) ≤ Wing.h t (Batch.On.batch x) - Wing.q t * Wing.e t
     (Batch.On.batch x) + C + (q - Wing.q t) * gain t x g + D * E + L * (gain t x g + E) + ε) =>
     have qq2 : ((Wing.h t (Batch.On.batch x) - Wing.q t * Wing.e t (Batch.On.batch x) + C + (q - Wing.q t) * gain t x g + D * E + L * (gain t x g + E) + ε) : ℝ) < (Wing.h t z - Wing.q t * (Wing.e t
       (Batch.On.batch x) + gain t x g) + ∑ i, Bid.credit b i (Swap.shot s i)) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination c + a + qq2 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq4)

end Wing

namespace Rig

/-- A specialization where Y becomes slim, retaining income at least H. -/
def Slim (g : Rig P (N → 𝓞 K) I V) (v H : ℝ) :=
  ∃ z : Desk P g.β, z.Dom id g.y id ∧
    ∃ S, z.Vanish (g.Y - S) ∧ Cubic v S ∧ H ≤ z.H S

variable {g : Rig P (N → 𝓞 K) I V} {v H : ℝ} (p : g.Slim v H)
include p

omit [NumberField K] [Fintype N] [Nonempty N] in
theorem income : H ≤ g.y.H g.Y := by
  obtain ⟨_,d,S,e,_,h⟩ := p
  exact h.trans ((combine.via_add e).trans ((d.comp g.Y).le_ent))

omit [Nonempty N] in
theorem gap (x : Batch.On P K N) {u : Batch.On P K N} {v' V' : ℝ}
    (w : Cubic v' u.signal) (fit : exp v + exp v' ≤ exp V') (big : 4 * HR.rad K ≤ exp V') :
    H + combine x.desk x.signal u.desk u.signal ≤
    combine x.desk x.signal g.y g.Y +
    lanes N * (dimℚ K * (V' - rdLog K/2 + 4 * HR.rad K / exp V')) := by
  obtain ⟨z,d,S,e,a,h⟩ := p
  apply le_trans (add_le_add h le_rfl)
  apply (combine.ruzsa ..).trans
  exact add_le_add ((combine.via_right e).trans (combine.dom_right (d.comp g.Y) _ _))
    ((a.neg.joined w fit).cap _ big)

end Rig


omit [Laws P] in
theorem Wing.eu_mass (t : Wing) (v : ℝ) :
    t.eu K N * (lanes N * (dimℚ K * v)) = v / t.L := by
  rw [Wing.eu]
  have d : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _
                             have q2 := @NumberField.to_charZero _ _ qi2
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (finrank ℚ K))
                             have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q6 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (finrank ℚ K))
                             have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q8 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                             have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                             have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q13
                             have q15 := Cash.Proof.normSub _ _ _ _ _ q6 q14 (@Cash.Proof.ajs ℝ _ _ _)
                             have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@deg_one _ _ qi2)
                             have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q19 := Cash.Proof.both _ _ _ _ _ _ _ q13 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q16))
                             have q22 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (finrank ℚ K)))) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 5 6
                               (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q10)) :);
                               (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q11 q12 q20 (@Cash.L.topD ℝ _ _) rfl :)
                             exact Classical.byContradiction q22)
  field_simp

theorem Wing.clip [Spectrum.WAPI] [IsGalois ℚ K]
    {x : Batch.On P K N} {g : Rig P (N → 𝓞 K) I V}
    {t : Wing} {w v v' V' H : ℝ} (h : t.Fly ι w x.batch)
    (p : g.Slim v H) (fits : exp v + exp v' ≤ exp V')
    (big : 4 * HR.rad K ≤ exp v') :
    ∃ y : Batch P K, t.Fly ι v' y ∧ t.h y ≤ t.h x.batch ∧
      t.deficit v' y ≤
        t.gain x g + (t.fuel K V' - t.eu K N * H) +
          (4 * HR.rad K / exp V' + 4 * HR.rad K / exp v') / t.L := by
  obtain ⟨u,f,e,c⟩ := full_cube P N big
  have mx : Mark ι t.high t.m x.desk x.signal := h.marked
  obtain ⟨y,tg,_,wait,e',c'⟩ := stain u mx
  have cube : Cubic v' y.signal := by
    intro a; obtain ⟨b,i⟩ := wait a; rw [i]; exact f _
  refine ⟨y.batch,⟨tg,cube⟩,?_,?_⟩
  · rw [←height,←height]
    rw [c,add_zero] at c'
    exact mul_le_mul_of_nonneg_left c' (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 qi2 _ _ _ _
                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            let q4 := Cash.Proof.pre (hu t N) 1 Cash.Proof.eps
                                            have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                            have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (hu t N)) q3 q5
                                            have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@hu_pos t _ _ qi2)
                                            have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (hu t N)) q9
                                            have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                            have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                            have q15 := fun (q1 : ¬0 ≤ hu t N) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q7)
                                              (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                            exact Classical.byContradiction q15))
  · have nn : 0 ≤ t.eu K N := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 qi3 qi4 _ _ _ _
                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@eu_pos t _ _ qi2 _ _ qi4)
                                  have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (eu t K N)) q5
                                  have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eu t K N) 1 Cash.Proof.eps))
                                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                  have q11 := fun (q1 : ¬0 ≤ eu t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3)
                                    (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                  exact Classical.byContradiction q11)
    have gap := mul_le_mul_of_nonneg_left (Rig.gap p x f fits (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2 _ _ _ _ _ _
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps))
                                                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) q4 q5
                                                                   have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (Cash.L.Rules.exp v))
                                                                   have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   let q9 := Cash.Proof.pre (rexp v') 1 Cash.Proof.eps
                                                                   have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q11
                                                                   let q13 := Cash.Proof.pre (rexp V') 1 Cash.Proof.eps
                                                                   have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                   have q15 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q9))
                                                                   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp V')) q12 (Cash.Proof.right1 _ _ _ _ _ q14 q15)
                                                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 fits
                                                                   have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q19 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q20 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q18 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q23 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q8 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q17))
                                                                   have q27 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ q9))) Cash.Proof.Kind.ge q26
                                                                   let q28 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q28) rfl
                                                                   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) q29
                                                                   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp V')) q19
                                                                   have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                                   have q34 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
                                                                   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
                                                                   have q36 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 3⟩ q13)
                                                                   have q41 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q42 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                                   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q44 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q44 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                   have q46 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                   have q47 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 4, 0⟩ q28)
                                                                   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v')) (Cash.Proof.normNeg _ _ _ q30 q46) q47
                                                                   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 big
                                                                   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                                                   have q51 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 3⟩ q9)
                                                                   have q52 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q34 q50 q51) (Cash.L.negD _ _ 5 q45 (Cash.L.packD _ _ q49))
                                                                   have q53 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 3⟩ q9)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q43 q52)
                                                                   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
                                                                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                                                   have q56 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 4, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                                   have q57 := Cash.Proof.hmul _ _ _ _ _ q53 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q56)
                                                                   have q60 := fun (q1 : ¬4 * HR.rad K ≤ rexp V') => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q31 q32)
                                                                     (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q34 q35 q36)
                                                                     (Cash.L.packD _ _ q33) :); have q38 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 3⟩ q13)) Cash.Proof.Kind.gt q37 :);
                                                                     have q39 := (Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf ℝ _ q28 _ q28 _ _ _
                                                                     (@Cash.Proof.epsR ℝ q3 q28) rfl) (@Cash.Proof.mLeaf ℝ _ q13 _ q13 _ _ _ (@Cash.Proof.epsR ℝ q3 q13) rfl) q32) :);
                                                                     have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q19
                                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q58 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q57 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q46 (@Cash.Proof.azr ℝ _ _)) q20 (@Cash.Proof.azr ℝ _ _)) :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _
                                                                     (Cash.L.packD _ _ q7)) q58 q8 :); (Cash.Proof.hfalse q59 :)
                                                                   exact Classical.byContradiction q60))) nn
    rw [mul_add,mul_add,gain_eq,eu_mass] at gap
    have lo : dimℚ K * (v' - rdLog K / 2 - 4 * HR.rad K / exp v') ≤
        log (chest K v').card := by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2 _ _ _ _ _ _
                                     have q2 := @NumberField.to_charZero _ _ qi2
                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                     have q5 := @Cash.Rules.abs_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (log (Nat.cast (Finset.card (chest K v'))) - Nat.cast (finrank ℚ K) * (v' - rdLog K / 2))
                                     have q10 := fun (q1 : ¬Nat.cast (finrank ℚ K) * (v' - rdLog K / 2 - 4 * HR.rad K / rexp v') ≤ log (Nat.cast (Finset.card (chest K v')))) =>
                                       have q6 : ((-(log (Nat.cast (Finset.card (chest K v'))) - Nat.cast (finrank ℚ K) * (v' - rdLog K / 2))) : ℝ) ≤ (|log (Nat.cast (Finset.card (chest K v'))) - Nat.cast
                                         (finrank ℚ K) * (v' - rdLog K / 2)|) := ((And.left (And.right (And.right q5))) :);
                                       have q7 : ((log (Nat.cast (Finset.card (chest K v')))) : ℝ) < (Nat.cast (finrank ℚ K) * (v' - rdLog K / 2 - 4 * HR.rad K / rexp v')) := ((not_le.mp q1) :);
                                       have q8 : ((|log (Nat.cast (Finset.card (chest K v'))) - Nat.cast (finrank ℚ K) * (v' - rdLog K / 2)|) : ℝ) ≤ (Nat.cast (finrank ℚ K) * (4 * HR.rad K / rexp v')) := ((And.right
                                       (@chest_exp _ _ qi2 _ big)) :); (lt_irrefl _ (by linear_combination q6 + q7 + q8 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q10)
    have ub := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left lo (lane_pos N).le) nn
    rw [eu_mass,←e] at ub
    rw [deficit,←energy,e',mul_sub,mul_add]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q9 := fun (q1 : ¬fuel t K v' - (eu t K N * Desk.e x.desk + eu t K N * Desk.e u.desk - eu t K N * combine x.desk x.signal u.desk u.signal) ≤ gain t x g + (fuel t K V' - eu t K N * H) + (4 * HR.rad K / rexp V' + 4 * HR.rad K / rexp v') / Nat.cast t.L) =>
       have q4 : ((eu t K N * H + eu t K N * combine x.desk x.signal u.desk u.signal) : ℝ) ≤ (eu t K N * Desk.e x.desk + gain t x g + (V' - rdLog K / 2 + 4 * HR.rad K / rexp V') / Nat.cast t.L) := (gap :);
       have q5 : (((v' - rdLog K / 2 - 4 * HR.rad K / rexp v') / Nat.cast t.L) : ℝ) ≤ (eu t K N * Desk.e u.desk) := (ub :);
       have q6 : ((gain t x g + (fuel t K V' - eu t K N * H) + (4 * HR.rad K / rexp V' + 4 * HR.rad K / rexp v') / Nat.cast t.L) : ℝ) < (fuel t K v' - (eu t K N * Desk.e x.desk + eu t K N * Desk.e u.desk - eu t K N * combine x.desk x.signal u.desk u.signal)) := ((not_le.mp q1) :);
       have q7 : ((fuel t K v' - fuel t K V') : ℝ) = ((v' - V') / Nat.cast t.L) := ((@fuel_sub t _ _ qi4 v' V') :); (lt_irrefl _ (by linear_combination q4 + q5 + q6 + q7 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
