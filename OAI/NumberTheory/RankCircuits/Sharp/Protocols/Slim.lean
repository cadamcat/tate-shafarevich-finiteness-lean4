-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Trial
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Dock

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

namespace Plan

variable (p : Plan K)

/-- Budget in nats per lane for protective pads. -/
def pads := p.pad.card * log 2
def unprotected := ∑ i ∈ p.d.unpad, (p.band i).ell

theorem effective :
    p.t.fuel K p.v ≤ p.cap - p.u * (p.unprotected + p.pads) + p.eps := by
  have g : dimℚ K * (p.v - rdLog K / 2 - p.t.L * p.eps) - p.t.m*p.t.b.ell ≤
      p.size - (p.unprotected + p.pads) := p.good.entropy
  rw [cap,u,Wing.fuel]
  have d : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2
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
  have l : 0 < (p.t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL p.t))
                                have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                  Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                  (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 p.t.L)
                                have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) q19
                                have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                  (Nat.cast p.t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast p.t.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                  (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                               (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                exact Classical.byContradiction q37)
  field_simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @NumberField.to_charZero _ _ qi2
   have q5 := fun (q1 : ¬(p.v * 2 - rdLog K) * Nat.cast (finrank ℚ K) - 2 * Nat.cast p.t.m * Band.ell p.t.b ≤ 2 * (size p - (unprotected p + pads p) + Nat.cast (finrank ℚ K) * Nat.cast p.t.L * eps p)) =>
     have q3 : ((2 * (size p - (unprotected p + pads p) + Nat.cast (finrank ℚ K) * Nat.cast p.t.L * eps p)) : ℝ) < ((p.v * 2 - rdLog K) * Nat.cast (finrank ℚ K) - 2 * Nat.cast p.t.m * Band.ell p.t.b) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination g + (1 / 2) * q3 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q5)

def inner := p.v + p.t.L * p.eps
def outer := p.v + p.t.L * if p.soft then p.C * p.g else p.eps

namespace Trial

variable {p} {ι : K →+* F} [Fintype N]
variable (s : p.Trial P ι N)

def delta (z : s.β) (i) := (s.read i - s.goal i) z

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N] (c : p.Comfortable P ι)
include c


theorem pin {z : Desk P s.β}
    (h : Holds s.y z id) (pad : ∀ i ∈ p.pad, Mark ι (p.band i) 1 z (s.goal i)) :
    p.t.eu K N * z.H s.delta ≤ ∑ i, p.limit i + p.u * p.unprotected := by
  classical
  let e (i) := if i ∈ p.d.unpad then (p.band i).ell else 0
  have b (i) : z.H (s.read i - s.goal i) ≤ lanes N * (p.shelf i + e i) := by
    unfold e
    split
    · exact c.plain (s.aim i)
    · rename_i f
      have hi : i ∈ p.pad := by simpa [Encoder.Design.unpad,Plan.d] using f
      rw [add_zero]
      exact c.marked (s.aim i) (((s.marked i).holds h).sub (pad i hi))
  apply (mul_le_mul_of_nonneg_left
    ((joint_cap z (fun i => s.read i - s.goal i)).trans
      (Finset.sum_le_sum fun i _ => b i)) (by (set_option backward.isDefEq.respectTransparency false in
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
                                               exact Classical.byContradiction q11))).trans
  have sum : ∑ i, e i = p.unprotected := by simp [e,unprotected]
  simp_rw [limit]
  rw [←Finset.mul_sum,p.emul,Finset.sum_add_distrib,sum,mul_add,Finset.mul_sum]


theorem slim :
    ∃ H, s.rig.Slim p.inner H ∧ p.t.fuel K p.v - 12*p.eps ≤ p.t.eu K N * H := by
  obtain ⟨b,z,band,d,h,f,m⟩ :=
    land ι s.y p.pad s.goal p.band p.good.ratio p.eps_pos.1
  let r := z.reveal s.delta
  have special (x : Desk P s.β) (hx : r.k.Carries id x id) :
      x.Vanish (s.Y - s.Z) ∧ (x.Vanish s.Z → x.e = 0) := by
    have hz := r.kernel.carry.trans hx
    refine s.run.specialize x (h.trans hz) (fun i => ?_) (fun i hi l => ⟨_,(band i).2,?_⟩)
    · exact (r.kernel.vanish.carry (hx.comp s.delta)).comp (fun a => a i)
    · exact (m i hi l).carry (hz.comp (fun a => s.goal i a l))
  have rich : r.k.H s.Z = r.k.e := full_signal (fun x hx => (special x hx).2)
  refine ⟨_,⟨r.k,r.kernel.dom.trans d,s.Z,(special _ (.refl _ _)).1,s.run.slim,rich.ge⟩,?_⟩
  have loss := s.pin c (.of_dom h d) (fun i hi => (m i hi).narrow (band i).1)
  have e := mul_le_mul_of_nonneg_left f (p.t.eu_pos (K := K) N).le
  rw [mul_add,p.emul] at e
  change _ ≤ _ + p.u * (p.pads + p.eps) at e
  have tiny : p.u * p.eps ≤ p.eps := by unfold u; (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2 _ _ _ _ _
                                                   have q2 := @NumberField.to_charZero _ _ qi2
                                                   let q3 : ℝ := Nat.cast (finrank ℚ K)
                                                   let q4 : ℝ := Nat.cast p.t.L
                                                   let q5 := q3 * q4
                                                   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)
                                                   have q11 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q7 q9)
                                                   have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                                   have q16 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q16
                                                   have q18 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q17 q18
                                                   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                   have q24 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q7 q23)
                                                   have q25 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q25
                                                   have q27 := @Cash.Proof.ajs ℝ q7 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q26 q27
                                                   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (@deg_one _ _ qi2)
                                                   have q30 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q11 q30 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q32 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q25 q32 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q34 := Cash.L.negD _ _ 6 q33 (Cash.L.negD _ _ 5 q31 (Cash.L.packD _ _ q29))
                                                   have q36 := fun (q22 : Cash.L.D q23 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q23) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q24
                                                     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q22 q13 q34 (@Cash.L.topD ℝ _ _) rfl
                                                   have q38 := And.left (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
                                                   let q40 := q5⁻¹
                                                   let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
                                                   have q42 := @Cash.Proof.cLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q40) q42
                                                   have q44 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                                   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q43 q44
                                                   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
                                                   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (eps p)) q48 (@Cash.Proof.azr ℝ q7 q49)
                                                   have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 (And.left (@eps_pos _ _ qi2 p))
                                                   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q41)
                                                   have q54 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q55 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.azr ℝ q7 q53)
                                                   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q41) rfl
                                                   have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normAtom ℝ q7 q40) q56
                                                   have q58 := Cash.Proof.preR (eps p) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q41)
                                                   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                   have q60 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 q5) q57) (@Cash.Proof.normAtom ℝ q7 (eps p)) q59
                                                   have q61 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (eps p)) q61
                                                   have q63 := @Cash.Proof.aj ℝ q7 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
                                                   let q65 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
                                                   have q66 := @Cash.Proof.cLeaf ℝ q7 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q67 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
                                                   have q68 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                   let q69 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                                   have q77 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
                                                   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                                   have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q4) q78
                                                   have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q81 := Cash.Proof.normSub _ _ _ _ _ q79 q80 (@Cash.Proof.azr ℝ _ _)
                                                   have q93 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q25 q93 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)
                                                   let q103 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                   let q104 := Cash.Proof.node q102 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q103))
                                                   have q105 := Cash.L.linkGiven _ _ _ q79 (@Cash.Proof.normAtom ℝ _ _)
                                                   have q106 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q107 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q108 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q103)
                                                   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q106 (Cash.Proof.left0 _ _ _ _ _ q107 q108) q108
                                                   have q110 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q105 q78 (@Cash.Proof.aj ℝ q7 q102 q10) q109
                                                   have q111 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q112 := @Cash.Proof.cLeaf ℝ q7 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q113 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q113 q112 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q119 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)
                                                   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q119 (@Eq.refl Bool true)
                                                   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q103) rfl
                                                   have q122 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)
                                                   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 (@Eq.refl Bool true)
                                                   have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q103)
                                                   have q125 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                     (Cash.L.Lg q9) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q103))
                                                   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q120 (Cash.Proof.mulL _ _ _ _ _ _ q123 q121 q124) q125
                                                   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps)
                                                   let q129 := Cash.Proof.node (Cash.Proof.node q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                   have q130 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ q79 q79 (@Cash.Proof.normAtom ℝ q7 q40)) (@Cash.Proof.normAtom ℝ _ _)
                                                   have q131 := @Cash.Proof.aj ℝ q7 q128 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                                   have q132 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q133 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                   have q134 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q132 q133) q66 q68
                                                   have q135 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q130 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) q59 q131 q134
                                                   have q137 := @Cash.Proof.cLeaf ℝ q7 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q138 := @Cash.Proof.cLeaf ℝ q7 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q139 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q139 q138 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q140 q137 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q150 := @Cash.Proof.azr ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)) q128)
                                                   have q151 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q137 (@Cash.Proof.azr ℝ _ _)) q124
                                                   have q152 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)) q128) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q103))
                                                   have q153 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q138 q150) q151 q152
                                                   have q157 := fun (q155 : Cash.L.D q102 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q23) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q24
                                                     (@Cash.Proof.azr ℝ q7 q102) _ 1 5 _ (@Cash.L.topD ℝ q7 q23) q13 q34 q155 rfl
                                                   have q158 := @Cash.L.unpackD ℝ q7 q102 Cash.Proof.Kind.ge (Cash.L.refute _ _ q157)
                                                   have q159 := @Cash.Proof.cLeaf ℝ q7 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q160 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q159
                                                   have q161 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q139
                                                   have q162 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q103) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps))
                                                   have q163 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q160 q161 q162) (And.right (And.right (Cash.L.Rules.inv q5)))
                                                   have q164 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q128 _ _ _ _ q132 q112 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q163)
                                                   have q165 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q128 (Cash.Proof.leaf ⟨1, 0, 0⟩ q103)) Cash.Proof.Kind.eq q164
                                                   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q103) rfl
                                                   have q167 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps)
                                                   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q167 (@Eq.refl Bool true)
                                                   have q169 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
                                                   have q170 := Cash.Proof.heqMul _ _ _ q165 (Cash.Proof.mulL _ _ _ _ _ _ q168 q166 q169)
                                                   have q171 := Cash.Proof.hadd _ _ _ _ _ q158 q170 (@Cash.Proof.right0 ℝ _ _ _ q102 _ _ (@Cash.Proof.aj ℝ _ q102 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q174 := fun (q1 : ¬1 / q5 * eps p ≤ eps p) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q60 q62 q63) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                     have q71 := (fun (q52 : Cash.L.D q53 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q49) q55
                                                     (Cash.Proof.left1 _ _ _ _ _ q66 q68) _ 1 1 _ q52 (Cash.L.packD _ _ q51) (Cash.L.packD _ _ q64) (@Cash.L.topD ℝ q7 q69) (@Eq.refl Bool true) :); have q73 := (fun (q47 : Cash.L.D
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q41 _ _ _ _ _ (@Cash.Proof.preR ℝ _ _ q41 _ q41 1 (@Cash.Proof.epsR ℝ _ q41)) rfl) _ 1 _ q47
                                                     (Cash.L.packD _ _ q51) (Cash.L.refute _ _ q71) rfl :); have q75 := (fun (q39 : q40 ≤ 0) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 q39 :);
                                                     have q74 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q46) (Cash.L.negD _ _ _ q42 (Cash.L.refute _ _ q73)) :); (Cash.L.botD _ q74 :) :); have q85 := (fun (q37 : Cash.L.D (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q8)) 6) => have q84 := (fun (q76 : 0 < q5) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q81 q76 :); have q83 := (Cash.L.intersect _ 1 _
                                                     (Cash.L.packD _ _ q82) q37 :); (Cash.L.botD _ q83 :) :); (Or.elim q38 q75 q84 :) :); have q87 := (fun (q21 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _
                                                     (@Cash.Proof.mLeaf ℝ _ _ q8 _ _ _ _ (@Cash.Proof.preL ℝ _ q3 _ q8 q8 1 (@Cash.Proof.epsL ℝ _ q8)) rfl) _ _ _ (Cash.L.refute _ _ q36) q21 (Cash.L.refute _ _ q85) rfl :);
                                                     have q88 := (@Cash.L.weaken ℝ _ q9 1 3 rfl (Cash.L.refute _ _ q87) :); have q90 := (fun (q15 : q4 = 0) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q15 :);
                                                     have q89 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q20) (Cash.L.negD _ _ _ q16 q88) :); (Cash.L.botD _ q89 :) :); have q97 := (fun (q14 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) 1) => have q96 := (fun (q91 : 1 ≤ q4) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                                     (@Cash.Proof.normSub ℝ _ q4 _ q9 _ _ (@Cash.Proof.normAtom ℝ q7 q4) q26 (@Cash.Proof.ajs ℝ _ q9 _)) q91 :); have q95 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q92)
                                                     (Cash.L.negD _ _ _ q94 q14) :); (Cash.L.botD _ q95 :) :); (Or.elim (Cash.L.Rules.natGap p.t.L) q90 q96 :) :); have q99 := (fun (q6 : Cash.L.D q10 2) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q12 (@Cash.Proof.azr ℝ q7 q10) _ 1 5 _
                                                     (@Cash.L.topD ℝ q7 q9) q13 (Cash.L.negD _ _ _ q94 (Cash.L.refute _ _ q97)) q6 rfl :); have q100 := (@Cash.L.unpackD ℝ q7 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q99) :);
                                                     have q117 := (fun (q101 : Cash.L.D q104 3) => Cash.L.orClash _ _ _ _ q110 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q85)) (Cash.L.negD _ _ _ q115 q101) :);
                                                     have q118 := (@Cash.L.unpackD ℝ q7 q104 Cash.Proof.Kind.eq (Cash.L.refute _ _ q117) :); have q136 := (@Cash.L.weaken ℝ _ q53 1 3 rfl (Cash.L.refute _ _ q71) :); have q143 := (fun
                                                     (q127 : Cash.L.D q129 3) => Cash.L.orClash _ _ _ _ q135 q136 (Cash.L.negD _ _ _ q141 q127) :); have q144 := (@Cash.L.unpackD ℝ q7 q129 Cash.Proof.Kind.eq (Cash.L.refute _ _ q143) :);
                                                     have q145 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q118 q126) q144 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q128 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q128)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q148 := (fun (q146 : Cash.L.D q69 6) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q49) q55 (Cash.Proof.left1 _ _ _ _ _ q66 q68) _ 1 1 _
                                                     (@Cash.L.topD ℝ q7 q53) (Cash.L.packD _ _ q51) (Cash.L.packD _ _ q64) q146 rfl :); have q149 := (@Cash.L.unpackD ℝ q7 q69 Cash.Proof.Kind.gt (Cash.L.refute _ _ q148) :);
                                                     have q154 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q145 q149 q153 :); have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q154 q171
                                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q128 q102 _ _ _ _ q106 q139 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q159 (@Cash.Proof.azr ℝ _ _))
                                                     (@Cash.Proof.azl ℝ _ _)) :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q100 q172 q113 :); (Cash.Proof.hfalse q173 :)
                                                   exact Classical.byContradiction q174)
  rw [r.kernel.e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ qi6
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := fun (q1 : ¬Wing.fuel p.t K p.v - 12 * eps p ≤ Wing.eu p.t K N * (Desk.e z - Desk.H z (delta s))) =>
     have q4 : ((cap p + ∑ i, limit p i) : ℝ) ≤ (Wing.eu p.t K N * Desk.e s.y + 10 * eps p) := ((@entropy _ _ qi2 S P _ _ qi4 _ p ι _ s qi6) :);
     have q5 : ((Wing.eu p.t K N * (Desk.e z - Desk.H z (delta s))) : ℝ) < (Wing.fuel p.t K p.v - 12 * eps p) := ((not_le.mp q1) :);
     have q6 : ((Wing.fuel p.t K p.v) : ℝ) ≤ (cap p - u p * (unprotected p + pads p) + eps p) := ((@effective _ _ qi4 p) :); (lt_irrefl _ (by linear_combination q4 + e + tiny + q5 + q6 + loss : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q8)

end Trial
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
