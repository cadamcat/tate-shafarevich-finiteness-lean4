-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.QPrice.Movement
public import OAI.NumberTheory.RankCircuits.PF.Game
public import OAI.NumberTheory.RankCircuits.PF.Chart

/-!
# Reservoir game

Finite actions: always a base stock (visible network at all ones).
Either stay there, add or remove a visible edge, or play a hidden-network
edge (removing a visible anchor cable if ending on the right). Fees
are such that if staying is optimal at given prices, then visible
lengths are correct within ε, hidden-network lengths within O(η),
with right end positioned at actual anchor distance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open scoped Classical

def line (K : Type) [Field K] {D : Type} (x y : D) : Bundle D K :=
  (log 2)⁻¹ • lot (dpack (Layout.wire x y Bool) (wire_nz K)
    (by intro i; simp only [wire]; split; exact isIntegral_one; exact isIntegral_zero))

lemma line_nn (K : Type) [Field K] {D : Type} (x y : D) : 0 ≤ line K x y :=
  smul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                   have q6 := fun (q3 : 0 ≤ (log 2)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)
                     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                   have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log 2)) q8
                   have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                   have q13 := fun (q7 : log 2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q7
                   have q14 := Or.imp q6 q13 (And.left (@Cash.Rules.inv_rule ℝ q4 (log 2)))
                   have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ((log 2)⁻¹)) q16
                   have q18 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))
                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q17 q18
                   have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log 2)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _))
                     (@Cash.Proof.azr ℝ _ _)) log2pos
                   have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q26 := fun (q1 : ¬0 ≤ (log 2)⁻¹) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩
                     (Cash.Proof.pre (log 2)⁻¹ 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q20 q16) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left q14 q22) q23 q24 :); (Cash.Proof.hfalse q25 :)
                   exact Classical.byContradiction q26)) (lot_nn _)

lemma Air.send_line {D : Type} (a : Air K) (x y : D) :
    ship a.embed (line K x y) = cable a.L x y := by
  rw [line,map_smul, ship_lot,embed_pack,cable]
  have h : a.σ ∘ wire Bool K = wire Bool a.L := by
    funext i; simp [wire,apply_ite a.σ]
  congr 3


lemma Air.line {D : Type} (a : Air K) {k : ℝ} (p : QPrice D a.v a.na k) (x y : D) :
    a.ticket p (PF.line K x y) = p.dist x y := by
  rw [ticket, LinearMap.comp_apply,send_line,value_cable]

lemma name_cable {D D' : Type} (f : D → D') (x y) :
    ship (name f) (cable K x y) = cable K (f x) (f y) := by
  rw [cable,map_smul,ship_lot,name_pack,cable]
  simp [Layout.wire]

namespace Chart
variable (C : Chart S)

inductive Node where
  | start | stop | core (x : C.H)
  deriving Fintype

def posn : C.Node → ℝ
  | .start => 0
  | .stop => C.A
  | .core x => x.val + C.R

def pin : C.Node → C.Site
  | .start => .inl C.L
  | .stop => .inl C.U
  | .core x => .inr x

abbrev Edge := C.V × C.V

inductive Move where
  | stay
  | plus (e : C.Edge)
  | minus (e : C.Edge)
  | path (x y : C.Node)
  deriving Fintype

instance : Nonempty C.Move := ⟨.stay⟩

def reaches (x y : C.Node) : ℝ :=
  if (x = .stop ↔ y = .stop) then 0 else 1

lemma reaches_bounds (x y) : 0 ≤ C.reaches x y ∧ C.reaches x y ≤ 1 := by
  rw [reaches]
  split <;> constructor <;> (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q4 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q7 := fun (q1 : @Not (@LE.le ℝ _ 0 0)) => have q5 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q4 (Cash.Proof.negLE _ _ _ q1) :); have q6 := (Cash.Proof.hadd _ _ _ _ _ q5 (@Cash.Proof.hz ℝ q2)
                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q6 :)
                                exact Classical.byContradiction q7)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q10 := fun (q1 : @Not (@LE.le ℝ _ 0 1)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2
                                  (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                                exact Classical.byContradiction q10)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q3
                                have q8 := fun (q1 : @Not (@LE.le ℝ _ 1 1)) => have q6 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Cash.Proof.negLE _ _ _ q1) :); have q7 := (Cash.Proof.hadd _ _ _ _ _ q6 (@Cash.Proof.hz ℝ q2)
                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q7 :)
                                exact Classical.byContradiction q8))

def anchor : C.Edge := (C.L,C.U)


section
variable (K) -- bundle

def lineV (e : C.Edge) : Bundle C.Site K := line K (.inl e.1) (.inl e.2)

def base : Bundle C.Site K := ∑ e, C.lineV K e

def wires : C.Move → Bundle C.Site K
  | .stay => C.base K
  | .plus e => C.base K + C.lineV K e
  | .minus e => C.base K - C.lineV K e
  | .path x y =>
    C.base K - C.reaches x y • C.lineV K C.anchor + line K (C.pin x) (C.pin y)

lemma wires_nn (m) : 0 ≤ C.wires K m := by
  have h (e) : 0 ≤ C.lineV K e := line_nn _ _ _
  have one (e) : C.lineV K e ≤ C.base K :=
    Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ e)
  have base : 0 ≤ C.base K := Finset.sum_nonneg fun i _ => h i
  cases m with
  | stay => exact base
  | plus => exact add_nonneg base (h _)
  | minus => exact sub_nonneg.mpr (one _)
  | path x y =>
    exact add_nonneg (sub_nonneg.mpr
      ((smul_le_of_le_one_left (h _) (C.reaches_bounds x y).2).trans (one _))) (line_nn _ _ _)

end


def score (η : ℝ) : C.Move → ℝ
  | .stay => 0
  | .plus e => -C.d e.1 e.2 - C.ε
  | .minus e => C.d e.1 e.2 - C.ε
  | .path x y => C.A * C.reaches x y - |C.posn x - C.posn y| - η

def reservoir (K : Type) [Field K] (η : ℝ) : Game C.Site K C.Move :=
  ⟨C.wires K,C.wires_nn K,C.score η⟩

/-- Desired metric control for this chart. -/
structure Sound (d : C.Site → C.Site → ℝ) (η : ℝ) : Prop where
  visible (x y : C.V) : |d (.inl x) (.inl y) - C.d x y| ≤ C.ε
  core (x y : C.H) : |d (.inr x) (.inr y) - abs (x.val - y.val)| ≤ 2*η
  left (x : C.H) : d (.inl C.L) (.inr x) ≤ x.val + C.R + η
  right (x : C.H) :
    d (.inr x) (.inl C.U) ≤ d (.inl C.L) (.inl C.U) - (x.val+C.R) + η

lemma core_range (x : C.H) : 0 < x.val + C.R ∧ x.val + C.R < C.A := by
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x.val 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q5 := Cash.Proof.both _ _ _ _ _ _ _ q3 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) q5
                      have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x.val 1 Cash.Proof.eps)))
                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                      have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 C.R) q3
                      have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x.val 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))
                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                      have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (@lo S C x)
                      have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x.val 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q11 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q18 := fun (q1 : ¬0 < x.val + C.R) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q9 q14 q16) :)
                      exact Classical.byContradiction q18)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let q3 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
                      have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 C.ε) q4
                      have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                      have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (@small S C)
                      let q9 := Cash.Proof.pre x.val 1 Cash.Proof.eps
                      have q10 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) q10
                      have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q12
                      let q14 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                      let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                      have q16 := @Cash.Proof.ajs ℝ q2 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C.R) q13 q16
                      have q18 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                      have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) q15
                      have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q11 (Cash.Proof.left0 _ _ _ _ _ q18 q19)
                      have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@hi S C x)
                      have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q14) rfl
                      have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 C.R) q22
                      have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                      have q25 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q26 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q28 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q5 q24) q27
                      have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q15
                      have q30 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) (@Cash.Proof.normAtom ℝ q2 C.R) q29
                      let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                      have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q31
                      have q33 := @Cash.Proof.aLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                      have q36 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q37 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q38 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q31
                      have q40 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q37 q38) q39
                      have q41 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q31)
                      have q43 := Cash.Proof.both _ _ _ _ _ _ _ q12 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                      have q45 := fun (q1 : ¬x.val + C.R < A C) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q28 q34) (Cash.Proof.negLT _ _ _ q1) :);
                        have q42 := (Cash.Proof.hadd _ _ _ _ _ q21 q35 (Cash.Proof.both _ _ _ _ _ _ _ q40 q36 q41) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q42 q43 :); (Cash.Proof.hfalse q44 :)
                      exact Classical.byContradiction q45))


lemma sound (a : Air K) {k : ℝ} (p : QPrice C.Site a.v a.na k) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ m, (C.reservoir K η).reward (a.ticket p) m ≤
      (C.reservoir K η).reward (a.ticket p) .stay) :
    C.Sound p.dist η := by
  simp only [Game.reward,reservoir] at h
  have path (x y) := h (.path x y)
  simp only [wires,score,map_add,map_sub,map_smul,lineV,Air.line,
    anchor,smul_eq_mul] at path
  have left (x : C.H) : p.dist (.inl C.L) (.inr x) ≤ x.val + C.R + η := by
    have := path .start (.core x)
    simp [reaches,pin,posn] at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := QPrice.dist p (Sum.inl (L C)) (Sum.inr x)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := -C.R + -x.val
     let q6 := Cash.Proof.pre C.R 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 C.R) q7
     let q9 := Cash.Proof.pre x.val 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x.val) q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q14 := Cash.Proof.normAdd _ _ _ _ _ q8 q11 (@Cash.Proof.aj ℝ q4 q12 q13)
     let q15 := Cash.Proof.pre |q5| 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q5|)) q16
     let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     let q19 := Cash.Proof.node q18 q12
     have q20 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q12 q18) (@Cash.Proof.aj ℝ q4 q19 q13)
     have q22 := fun (q3 : |q5| = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q17 q20) q3
     have q24 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q25 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     have q28 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q18 q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
     have q29 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q27 q18) q28
     have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q26) q17 q29
     have q32 := fun (q23 : |q5| = -q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q23
     have q33 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q5))
     have q35 := @Cash.Proof.normAtom ℝ q4 (DFunLike.coe (Air.ticket a p) (base K C))
     have q36 := Cash.Proof.normAdd _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.ajs ℝ _ _ _)
     have q37 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre η 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q37
     let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)
     have q40 := Cash.Proof.normSub _ _ _ _ _ q17 q38 (@Cash.Proof.ajs ℝ q4 q18 q39)
     let q41 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q43 := Cash.Proof.pre (DFunLike.coe (Air.ticket a p) (base K C)) 1 Cash.Proof.eps
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q45 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q42 q44) (Cash.Proof.node q39 q18)
     have q46 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre η 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q49 := @Cash.Proof.both ℝ _ q39 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)) q48 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q50 := @Cash.Proof.cLeaf ℝ q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.both ℝ _ q42 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q54 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q36 q40 q45) q53
     have q55 := Cash.Proof.normSub _ _ _ _ _ q35 q54 (@Cash.Proof.right1 ℝ _ _ _ q44 _ _ (@Cash.Proof.right1 ℝ _ _ _ q44 _ _ q51 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 this
     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ η _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q27 _ (@Cash.Proof.normAtom ℝ q4 x.val) (@Cash.Proof.normAtom ℝ q4 C.R) (@Cash.Proof.ajs ℝ _ _ q27)) (@Cash.Proof.normAtom ℝ q4 η)
       (@Cash.Proof.left0 ℝ _ q27 _ _ _ _ (@Cash.Proof.ajs ℝ _ q27 _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.both ℝ _ _ _ _ q13 _ _ _ (@Cash.Proof.both ℝ _ _ q27 q39 q12 _ _ _ q37 q7 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q10
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q57 (@Cash.Proof.right1 ℝ _ _ q13 q42 _ _ (@Cash.Proof.ajs ℝ _ q42 q13) (@Cash.Proof.aj ℝ _ _ _))
     have q61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q27 _ (@Cash.Proof.normAtom ℝ q4 x.val) (@Cash.Proof.normAtom ℝ q4 C.R) (@Cash.Proof.ajs ℝ _ _ q27))
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (@core_range S C x))
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
     have q64 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)
     have q65 := Cash.Proof.hmul _ _ _ _ _ q61 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64)
     have q66 := @Cash.Proof.aLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q67 := @Cash.Proof.aLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     let q68 := Cash.Proof.node q48 q27
     have q69 := @Cash.Proof.left1 ℝ _ q48 q12 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) q27 q68 q67 (@Cash.Proof.aj ℝ q4 q48 q27)
     have q70 := @Cash.Proof.aj ℝ q4 q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
     have q72 := Cash.Proof.both _ _ _ _ _ _ _ q47 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q73 := Cash.Proof.both _ _ _ _ _ _ _ q72 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q78 := fun (q1 : ¬q2 ≤ x.val + C.R + η) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 (Cash.Proof.negLE _ _ _ q1) :); have q60 := (Cash.Proof.hadd _ _ _ _ _ q56 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ q13 _
       (@Cash.Proof.both ℝ _ _ q48 q39 q12 _ _ _ q37 (@Cash.Proof.aj ℝ _ q48 q12) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right1 ℝ _ q13 q42 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) (@Cash.Proof.azr ℝ _ q13))
       (@Cash.Proof.aj ℝ _ _ q13)) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q60 q65 (Cash.Proof.both _ _ _ _ _ _ _ q69 q66 q70) :); have q75 := (fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq
       (Cash.Proof.node q19 q13)) => have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q71 q73 :); (Cash.Proof.hfalse q74 :) :); have q76 := (Or.resolve_left (Or.imp q22 q32 (And.right q33)) q75 :);
       have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q60 (@Cash.Proof.both ℝ _ _ _ _ q13 _ _ _ (@Cash.Proof.both ℝ _ q18 q27 q48 q12 _ _ _ q47 q7 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q10
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q77 :)
     exact Classical.byContradiction q78)
  have right (x : C.H) :
      p.dist (.inr x) (.inl C.U) ≤ p.dist (.inl C.L) (.inl C.U) - (x.val+C.R) + η := by
    have := path (.core x) .stop
    simp [reaches,pin,posn] at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := QPrice.dist p (Sum.inr x) (Sum.inl (U C))
     let q3 := QPrice.dist p (Sum.inl (L C)) (Sum.inl (U C))
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := x.val + C.R - A C
     let q7 := Cash.Proof.pre (A C) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q8
     let q10 := Cash.Proof.pre x.val 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.pre C.R 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 x.val) (@Cash.Proof.normAtom ℝ q5 C.R) (@Cash.Proof.ajs ℝ q5 q11 q13)
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     let q16 := Cash.Proof.node q15 q11
     have q17 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q11 q15) (@Cash.Proof.aj ℝ q5 q13 q16)
     let q18 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
     have q19 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q6|)) q19
     let q21 := Cash.Proof.node q13 q16
     let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q9 q17) q20 (@Cash.Proof.aj ℝ q5 q21 q22)
     have q25 := fun (q4 : |q6| = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q4
     have q27 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q27 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q32 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q9 q17) q31
     have q33 := Cash.Proof.normSub _ _ _ _ _ q32 q20 (@Cash.Proof.aj ℝ _ _ q22)
     have q35 := fun (q26 : |q6| = -q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q26
     have q36 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
     have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ q14 (@Cash.Proof.both ℝ _ q13 q11 _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.ajs ℝ _ _ _)
     let q39 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     let q41 := Cash.Proof.pre η 1 Cash.Proof.eps
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q45 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q43 q44) (Cash.Proof.node q40 q42)
     have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q40 q42) q45
     have q47 := Cash.Proof.normAdd _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q5 η) q46
     have q48 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q51 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     have q55 := @Cash.Proof.both ℝ _ q40 q42 q53 q54 Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q52 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q50 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q47 q56) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q53 q54 _ _ _ (@Cash.Proof.ajs ℝ _ _ q54) (@Cash.Proof.aj ℝ _ q53 _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q59 := @Cash.Proof.normAtom ℝ q5 (DFunLike.coe (Air.ticket a p) (base K C))
     let q60 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     let q62 := Cash.Proof.node q54 q61
     have q63 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q61 q54) (@Cash.Proof.aj ℝ q5 q53 q62)
     let q64 := Cash.Proof.pre (DFunLike.coe (Air.ticket a p) (base K C)) 1 Cash.Proof.eps
     let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
     let q66 := Cash.Proof.node q53 q62
     have q67 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.aj ℝ q5 q65 q66)
     let q68 := Cash.Proof.node q65 q66
     have q69 := Cash.Proof.right1 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q5 q22 q68)
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q71 := @Cash.Proof.aj ℝ q5 q70 (Cash.Proof.node q22 q68)
     have q72 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q2 _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ q53 _ q59 (@Cash.Proof.normNeg ℝ _ q3 q40 q53 (@Cash.Proof.normAtom ℝ q5 q3) q51) (@Cash.Proof.aj ℝ _ _ q53))
       (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.left1 ℝ _ _ q53 _ _ _ (@Cash.Proof.aj ℝ _ q53 _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normSub ℝ _ _ η _ q54 _ (@Cash.Proof.normSub ℝ _ _ _ _ q22 _ (@Cash.Proof.normAtom ℝ q5 (A C)) q20
       (@Cash.Proof.aj ℝ _ _ q22)) (@Cash.Proof.normNeg ℝ _ η q42 q54 (@Cash.Proof.normAtom ℝ q5 η) q52) (@Cash.Proof.left1 ℝ _ _ q22 q54 _ _ (@Cash.Proof.aj ℝ _ q22 q54) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.right1 _ _ _ _ _ q69 q71)
     have q73 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q74 := @Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q76 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q77 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
     have q79 := @Cash.Proof.both ℝ _ q54 q61 q42 q78 Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q80 := Cash.Proof.both _ _ _ _ _ _ _ q75 q79 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q81 := Cash.Proof.both _ _ _ _ _ _ _ q74 q80 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
     let q84 := Cash.Proof.node q40 (Cash.Proof.node q42 q78)
     have q85 := @Cash.Proof.both ℝ _ q22 q68 q82 (Cash.Proof.node q83 q84) Cash.Proof.z Cash.Proof.z Cash.Proof.z q73 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q86 := Cash.Proof.both _ _ _ _ _ _ _ q8 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q87 := @Cash.Proof.right0 ℝ _ q83 q84 q65 Cash.Proof.z q84 q74 (@Cash.Proof.azl ℝ q5 q84)
     let q88 := Cash.Proof.node q82 q84
     have q89 := @Cash.Proof.right1 ℝ _ q82 (Cash.Proof.node q83 q84) q65 q84 q88 q87 (@Cash.Proof.aj ℝ q5 q82 q84)
     have q90 := Cash.Proof.right1 _ _ _ _ _ q89 (@Cash.Proof.aj ℝ q5 q15 q88)
     have q91 := Cash.Proof.normSub _ _ _ _ _ q59 (Cash.Proof.normNeg _ _ _ q72 q86) q90
     have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 this
     have q93 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q70 _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) (@Cash.Proof.normNeg ℝ _ _ _ _ q14 (@Cash.Proof.both ℝ _ q13 q11 q43 q44 _ _ _ q27 q29
       (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q43 q44 q70 _ _ (@Cash.Proof.aj ℝ _ q70 q44) (@Cash.Proof.aj ℝ _ q43 _))) (And.right (@core_range S C x))
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q12) rfl
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
     let q97 := Cash.Proof.leaf ⟨0, 2, 0⟩ q10
     have q98 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q7) q97
     let q99 := Cash.Proof.leaf ⟨0, 2, 0⟩ q12
     have q100 := @Cash.Proof.aj ℝ q5 q99 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q7) q97)
     have q101 := Cash.Proof.mulL _ _ _ _ _ _ q94 (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q98) q100
     have q102 := Cash.Proof.hmul _ _ _ _ _ q93 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q101
     have q103 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q104 := Cash.Proof.right0 _ _ _ _ _ q103 (@Cash.Proof.aj ℝ q5 q70 q97)
     let q105 := Cash.Proof.node q70 q97
     have q106 := Cash.Proof.right1 _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q5 q99 q105)
     have q107 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q99 q105) q88
     have q108 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q92 q102 (Cash.Proof.left0 _ _ _ _ _ q106 q107)
     have q109 := @Cash.Proof.right1 ℝ _ q82 q84 q66 Cash.Proof.z q82 q80 (@Cash.Proof.azr ℝ q5 q82)
     have q110 := @Cash.Proof.aLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q111 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q112 := Cash.Proof.right1 _ _ _ _ _ q111 (@Cash.Proof.aj ℝ q5 q70 q44)
     let q113 := Cash.Proof.node q70 q44
     have q114 := Cash.Proof.both _ _ _ _ _ _ _ q110 q112 (@Cash.Proof.aj ℝ q5 q43 q113)
     have q115 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q43 q113) q82
     have q121 := fun (q1 : ¬q2 ≤ q3 - (x.val + C.R) + η) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q108
       (Cash.Proof.both _ _ _ _ _ _ _ q114 q109 q115) :); have q118 := (fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q22)) => have q117 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q116
       (@Cash.Proof.both ℝ _ q21 q22 _ q82 _ _ _ q31 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q117 :) :); have q119 := (Or.resolve_left (Or.imp q25 q35 (And.right q36)) q118 :);
       have q120 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q119 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q58 q92 (@Cash.Proof.both ℝ _ _ q66 q15 q88 q21 q82 _ q17 q109 (@Cash.Proof.aj ℝ _ q21 q82))) (@Cash.Proof.both ℝ _ _ q22 q21 q82 _ _ _
       (@Cash.Proof.both ℝ _ q43 q113 q13 q16 _ _ _ q48 (@Cash.Proof.both ℝ _ q70 q44 q15 q11 _ _ _ q8 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q120 :)
     exact Classical.byContradiction q121)
  refine ⟨?_,?_,left,right⟩
  · intro x y
    have lo := h (.minus (x,y))
    have hi := h (.plus (x,y))
    simp only [wires,score,map_add,map_sub,lineV,Air.line] at lo hi
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := QPrice.dist p (Sum.inl x) (Sum.inl y)
     let q3 := q2 - C.d x y
     let q4 := |q3|
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := |q3|
     let q8 := Cash.Proof.pre (C.d x y) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (C.d x y)) q9
     let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q10 (@Cash.Proof.aj ℝ q6 q12 q13)
     let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q16
     let q18 := Cash.Proof.node q12 q13
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q20 := Cash.Proof.normSub _ _ _ _ _ q14 q17 (@Cash.Proof.ajs ℝ q6 q18 q19)
     have q22 := fun (q5 : q7 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q5
     have q24 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q28 := @Cash.Proof.both ℝ _ q12 q13 q26 q27 Cash.Proof.z Cash.Proof.z Cash.Proof.z q24 q25 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q29 := Cash.Proof.node q26 q27
     have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q14 q28) q17 (@Cash.Proof.ajs ℝ q6 q29 q19)
     have q32 := fun (q23 : q7 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q23
     have q33 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
     have q35 := @Cash.Proof.normAtom ℝ q6 (DFunLike.coe (Air.ticket a p) (base K C))
     have q36 := Cash.Proof.normAdd _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.aj ℝ _ _ q12)
     let q37 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
     have q38 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) q38
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q41 := Cash.Proof.normSub _ _ _ _ _ q10 q39 (@Cash.Proof.ajs ℝ q6 q13 q40)
     let q42 := Cash.Proof.node q40 q18
     have q43 := @Cash.Proof.right1 ℝ _ q40 q13 q12 q18 q42 (@Cash.Proof.aj ℝ q6 q12 q13) (@Cash.Proof.aj ℝ q6 q40 q18)
     let q44 := Cash.Proof.pre (DFunLike.coe (Air.ticket a p) (base K C)) 1 Cash.Proof.eps
     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     have q46 := Cash.Proof.left1 _ _ _ _ _ q43 (@Cash.Proof.aj ℝ q6 q45 q42)
     have q47 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := @Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := Cash.Proof.both _ _ _ _ _ _ _ q48 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q50 := @Cash.Proof.both ℝ _ q45 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q49 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q51 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q36 q41 q46) q50
     have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azr ℝ _ _)) q51 (@Cash.Proof.right0 ℝ _ _ _ q45 _ _ q47 (@Cash.Proof.azl ℝ _ _))
     have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 hi
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q16 (@Cash.Proof.aj ℝ q6 q40 q18) (@Cash.Proof.azl ℝ q6 q42)
     have q56 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := @Cash.Proof.both ℝ _ q26 q27 q12 q13 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q9 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q58 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) q29 q40 q18 Cash.Proof.z Cash.Proof.z Cash.Proof.z q38 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q62 := Cash.Proof.normAdd _ _ _ _ _ q35 (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azr ℝ q6 q45)
     have q63 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 q45 q26 _ q35 (@Cash.Proof.normNeg ℝ _ q2 q12 q26 (@Cash.Proof.normAtom ℝ q6 q2) q24) (@Cash.Proof.aj ℝ _ q45 q26)) (@Cash.Proof.normSub ℝ _ _ _ q27 q40 _
       (@Cash.Proof.normAtom ℝ q6 (C.d x y)) q39 (@Cash.Proof.ajs ℝ _ q27 q40)) (@Cash.Proof.left1 ℝ _ q45 q26 _ _ _ (@Cash.Proof.right1 ℝ _ q40 q27 q26 q29 _ (@Cash.Proof.aj ℝ _ q26 q27) (@Cash.Proof.aj ℝ _ q40 q29))
       (@Cash.Proof.aj ℝ _ q45 _))
     have q64 := Cash.Proof.normNeg _ _ _ q63 (@Cash.Proof.both ℝ _ q45 _ _ _ _ _ _ q47 (@Cash.Proof.both ℝ _ q40 q29 _ q18 _ _ _ q48 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     have q65 := Cash.Proof.normSub _ _ _ _ _ q62 q64 (@Cash.Proof.right0 ℝ _ _ _ q45 _ _ q47 (@Cash.Proof.azl ℝ _ _))
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 lo
     have q67 := Cash.Proof.both _ _ _ _ _ _ _ q38 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q70 := fun (q1 : ¬q4 ≤ C.ε) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ q40 _ (@Cash.Proof.normAtom ℝ q6 q4) q39 (@Cash.Proof.aj ℝ _ _ q40)) (Cash.Proof.negLE _ _ _ q1) :);
       have q60 := (fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q18)) => have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 (Cash.Proof.hadd _ _ _ _ _ q54 q34 q55) q58 :); (Cash.Proof.hfalse q59 :) :);
       have q69 := (fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q29)) => have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q54 q61
       (@Cash.Proof.both ℝ _ _ q40 q19 q29 _ _ _ q16 (@Cash.Proof.aj ℝ _ q40 q29) (@Cash.Proof.azl ℝ _ _))) q67 :); (Cash.Proof.hfalse q68 :) :); (Or.elim (Or.imp q22 q32 (And.right q33)) q60 q69 :)
     exact Classical.byContradiction q70)

  · have low (x y : C.H) : y.val - x.val ≤ p.dist (.inr x) (.inr y) + 2*η := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := QPrice.dist p (Sum.inr x) (Sum.inr y)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 : (↥C.V ⊕ ↥C.H) := Sum.inl (U C)
       have q5 := @QPrice.dist_triangle (Site C) a.L a.field a.v a.na k p (Sum.inl (L C)) (Sum.inr x) q4
       let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q7 := QPrice.dist p (Sum.inl (L C)) (Sum.inr x)
       let q8 := QPrice.dist p (Sum.inr x) q4
       have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normAtom ℝ q6 q8) (@Cash.Proof.aj ℝ _ _ _)
       have q10 := @Cash.Proof.normAtom ℝ q6 (QPrice.dist p (Sum.inl (L C)) q4)
       let q11 := Cash.Proof.pre (QPrice.dist p (Sum.inl (L C)) q4) 1 Cash.Proof.eps
       have q12 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q13 := Cash.Proof.pre q8 1 Cash.Proof.eps
       let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
       let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
       let q16 := Cash.Proof.pre q7 1 Cash.Proof.eps
       let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
       have q18 := @Cash.Proof.aj ℝ q6 q17 (Cash.Proof.node q14 q15)
       have q19 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q14 q15) q18
       have q20 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q12) q19
       have q21 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q20 q5
       let q22 := Cash.Proof.pre η 1 Cash.Proof.eps
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q22) rfl
       have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 η) q23
       have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q24 (@Cash.Proof.ajs ℝ _ _ _)
       have q26 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       let q27 := Cash.Proof.pre q2 1 Cash.Proof.eps
       have q28 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       let q30 := Cash.Proof.pre x.val 1 Cash.Proof.eps
       have q31 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 x.val) q31
       let q33 := Cash.Proof.pre y.val 1 Cash.Proof.eps
       let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
       let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 y.val) q32 (@Cash.Proof.aj ℝ q6 q34 q35)
       let q37 := Cash.Proof.leaf ⟨0, 2, 0⟩ q22
       let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
       let q39 := Cash.Proof.node q38 q35
       have q40 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q34 q37) q39
       have q41 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q34 q37) (@Cash.Proof.ajs ℝ q6 q35 q38) q40
       have q42 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q25 q29) q41
       have q44 := @QPrice.dist_triangle (Site C) a.L a.field a.v a.na k p (Sum.inr x) (Sum.inr y) q4
       let q45 := QPrice.dist p (Sum.inr y) q4
       have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q45) (@Cash.Proof.ajs ℝ _ _ _)
       have q47 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
       have q49 := @Cash.Proof.normNeg ℝ _ q8 q14 q48 (@Cash.Proof.normAtom ℝ q6 q8) q47
       let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
       let q51 := Cash.Proof.pre q45 1 Cash.Proof.eps
       let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
       have q53 := @Cash.Proof.aj ℝ q6 q52 (Cash.Proof.node q48 q50)
       have q54 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q50 q48) q53
       have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q49 q54) q44
       let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
       let q57 := Cash.Proof.pre C.R 1 Cash.Proof.eps
       let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
       have q59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x.val) (@Cash.Proof.normAtom ℝ q6 C.R) (@Cash.Proof.ajs ℝ q6 q56 q58)
       let q60 := Cash.Proof.node q58 q56
       let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
       have q62 := Cash.Proof.normAdd _ _ _ _ _ q59 (@Cash.Proof.normAtom ℝ q6 η) (@Cash.Proof.ajs ℝ q6 q60 q61)
       have q63 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
       have q65 := @Cash.Proof.normNeg ℝ _ q7 q17 q64 (@Cash.Proof.normAtom ℝ q6 q7) q63
       have q66 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q64 q61) q60
       have q67 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q61 q64) q66
       have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q62 q65 q67) (left x)
       have q69 := @Cash.Proof.cLeaf ℝ q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q70 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
       have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q34 q58 _ (@Cash.Proof.normAtom ℝ q6 y.val) (@Cash.Proof.normAtom ℝ q6 C.R) (@Cash.Proof.aj ℝ _ q34 q58)) q71
       let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
       let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
       let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
       have q76 := @Cash.Proof.aj ℝ q6 q75 (Cash.Proof.node q74 q73)
       have q77 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q73 q74) q76
       have q78 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q72 q77) (@Cash.Proof.normAtom ℝ q6 η) (@Cash.Proof.left0 ℝ _ q75 _ q61 _ _ (@Cash.Proof.aj ℝ _ q75 q61) (@Cash.Proof.aj ℝ _ _ _))
       have q79 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
       have q81 := @Cash.Proof.normNeg ℝ _ q45 q52 q80 (@Cash.Proof.normAtom ℝ q6 q45) q79
       let q82 := Cash.Proof.node q80 q74
       have q83 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q74 q80) (@Cash.Proof.aj ℝ q6 q82 q73)
       have q84 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q75 q61) (Cash.Proof.node q82 q73)
       have q85 := Cash.Proof.normSub _ _ _ _ _ q78 q81 (Cash.Proof.left1 _ _ _ _ _ q83 q84)
       have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 (right y)
       have q87 := @Cash.Proof.aLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q88 := Cash.Proof.leaf ⟨2, 0, 0⟩ q22
       let q89 := Cash.Proof.node q64 q88
       have q90 := @Cash.Proof.left1 ℝ _ q64 q61 q61 q88 q89 q87 (@Cash.Proof.aj ℝ q6 q64 q88)
       have q91 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q6 q75 q89)
       have q92 := @Cash.Proof.right1 ℝ _ q80 q74 q58 Cash.Proof.z q80 q70 (@Cash.Proof.azr ℝ q6 q80)
       let q93 := Cash.Proof.node q56 q73
       have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 (@Cash.Proof.aj ℝ q6 q56 q73) (@Cash.Proof.aj ℝ q6 q80 q93)
       let q95 := Cash.Proof.node q75 q89
       have q96 := @Cash.Proof.aj ℝ q6 q95 (Cash.Proof.node q80 q93)
       have q97 := Cash.Proof.hadd _ _ _ _ _ q68 q86 (Cash.Proof.both _ _ _ _ _ _ _ q91 q94 q96)
       let q98 := Cash.Proof.node q50 q93
       have q99 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q50 q93) (@Cash.Proof.aj ℝ q6 q48 q98)
       let q100 := Cash.Proof.node q48 q98
       have q101 := Cash.Proof.both _ _ _ _ _ _ _ q79 q99 (@Cash.Proof.azl ℝ q6 q100)
       have q102 := Cash.Proof.right1 _ _ _ _ _ q101 (@Cash.Proof.aj ℝ q6 q95 q100)
       have q103 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q55 q97 q102
       have q104 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q105 := @Cash.Proof.right1 ℝ _ q64 q88 q37 Cash.Proof.z q64 q104 (@Cash.Proof.azr ℝ q6 q64)
       have q106 := @Cash.Proof.both ℝ _ q34 q37 q75 q89 Cash.Proof.z q64 q64 q69 q105 (@Cash.Proof.azl ℝ q6 q64)
       have q107 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q108 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q109 := @Cash.Proof.right0 ℝ _ q56 q73 q35 Cash.Proof.z q73 q108 (@Cash.Proof.azl ℝ q6 q73)
       have q110 := @Cash.Proof.both ℝ _ q38 q35 q50 q93 Cash.Proof.z q73 q73 q107 q109 (@Cash.Proof.azl ℝ q6 q73)
       let q111 := Cash.Proof.node q48 q73
       have q112 := @Cash.Proof.right1 ℝ _ q48 q98 q39 q73 q111 q110 (@Cash.Proof.aj ℝ q6 q48 q73)
       have q113 := @Cash.Proof.both ℝ _ (Cash.Proof.node q34 q37) q39 q95 q100 q64 q111 (Cash.Proof.node q64 q111) q106 q112 (@Cash.Proof.aj ℝ q6 q64 q111)
       have q116 := fun (q1 : ¬y.val - x.val ≤ q2 + 2 * η) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q43 q103 q113 :);
         have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q114 (@Cash.Proof.both ℝ _ q17 _ q64 q111 _ _ _ q63 (@Cash.Proof.both ℝ _ q14 q15 q48 q73 _ _ _ q47 (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)
         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :)
       exact Classical.byContradiction q116)
    intro x y
    have hi := path (.core x) (.core y)
    simp [reaches,pin,posn] at hi
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := QPrice.dist p (Sum.inr x) (Sum.inr y)
     let q3 := q2 - |x.val - y.val|
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q8 := |q3|
     let q9 := x.val - y.val
     let q10 := Cash.Proof.pre |q9| 1 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q9|)) q11
     let q13 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q12 (@Cash.Proof.ajs ℝ q7 q14 q15)
     let q17 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q18 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q18
     let q20 := Cash.Proof.node q15 q14
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q22 := Cash.Proof.normSub _ _ _ _ _ q16 q19 (@Cash.Proof.ajs ℝ q7 q20 q21)
     have q24 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q6
     have q26 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q29 := @Cash.Proof.both ℝ _ q15 q14 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q27 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q30 := Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q31 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q16 q29) q19 (@Cash.Proof.ajs ℝ q7 q30 q21)
     have q33 := fun (q25 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q25
     have q34 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
     have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q37 := Cash.Proof.pre η 1 Cash.Proof.eps
     have q38 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
     have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 η) q36 q38
     have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 hη
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q37) rfl
     have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 η) q41
     have q43 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (Cash.Proof.normNeg _ _ _ q42 q43) (@Cash.Proof.aj ℝ _ _ _)
     have q46 := @Cash.Proof.normAtom ℝ q7 (DFunLike.coe (Air.ticket a p) (base K C))
     have q47 := Cash.Proof.normAdd _ _ _ _ _ q46 (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.aj ℝ _ _ q14)
     have q48 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 η) q48
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q51 := Cash.Proof.normSub _ _ _ _ _ q12 q49 (@Cash.Proof.aj ℝ q7 q15 q50)
     let q52 := Cash.Proof.pre (DFunLike.coe (Air.ticket a p) (base K C)) 1 Cash.Proof.eps
     let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     let q54 := Cash.Proof.node q50 q14
     have q55 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q14 q50) (@Cash.Proof.aj ℝ q7 q53 q54)
     have q56 := @Cash.Proof.aj ℝ q7 q15 (Cash.Proof.node q53 q54)
     have q57 := Cash.Proof.normAdd _ _ _ _ _ q47 q51 (Cash.Proof.right1 _ _ _ _ _ q55 q56)
     have q58 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := Cash.Proof.both _ _ _ _ _ _ _ q59 q27 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q58 q60 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q26 q61 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q63 := Cash.Proof.normSub _ _ _ _ _ q46 (Cash.Proof.normNeg _ _ _ q57 q62) (@Cash.Proof.right1 ℝ _ q28 _ q53 _ _ (@Cash.Proof.right0 ℝ _ _ _ q53 _ _ q58 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q28 _))
     have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 hi
     have q66 := @Cash.Proof.aLeaf ℝ q7 q37 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := Cash.Proof.both _ _ _ _ _ _ _ q18 q66 (@Cash.Proof.azl ℝ q7 q50)
     let q73 := Cash.Proof.pre y.val 1 Cash.Proof.eps
     have q74 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 y.val) q74
     let q76 := Cash.Proof.pre x.val 1 Cash.Proof.eps
     let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
     have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 x.val) q75 (@Cash.Proof.ajs ℝ q7 q77 q78)
     let q80 := Cash.Proof.node q15 q77
     have q81 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q77 q15) (@Cash.Proof.aj ℝ q7 q78 q80)
     have q83 := fun (q72 : |q9| = q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q79 q12 q81) q72
     have q85 := @Cash.Proof.cLeaf ℝ q7 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
     let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
     have q90 := @Cash.Proof.aj ℝ q7 q89 (Cash.Proof.node q15 q88)
     have q91 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q88 q15) q90
     have q92 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q79 q87) q12 q91
     have q94 := fun (q84 : |q9| = -q9) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 q84
     have q95 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q9))
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q42 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ q79 q87)
       (@Cash.Proof.both ℝ _ _ _ q89 q88 _ _ _ (@Cash.Proof.ajs ℝ _ _ q89) (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.aj ℝ _ _ _))) (low y x)
     have q99 := @QPrice.dist_comm (Site C) a.L a.field a.v a.na k p (Sum.inr x) (Sum.inr y)
     have q100 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ q2 q14 _ (@Cash.Proof.normAtom ℝ q7 q2) q27) (@Cash.Proof.aj ℝ _ _ _)) q99
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q13) (@Eq.refl Bool true)
     let q102 := Cash.Proof.pre (QPrice.dist p (Sum.inr y) (Sum.inr x)) 1 Cash.Proof.eps
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q102) (@Eq.refl Bool true)
     have q104 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) q14
     have q105 := Cash.Proof.heqMul _ _ _ q100 (Cash.Proof.mulL _ _ _ _ _ _ q103 q101 q104)
     have q107 := @Cash.Proof.cLeaf ℝ q7 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) q21 Cash.Proof.z Cash.Proof.z Cash.Proof.z q107 q18 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q109 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.azr ℝ q7 q89)
     have q110 := @Cash.Proof.aj ℝ q7 q89 (Cash.Proof.node q28 q88)
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 (@Cash.Proof.ajs ℝ q7 q88 q28) q110
     let q116 := Cash.Proof.leaf ⟨2, 0, 0⟩ q37
     have q117 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q42 (@Cash.Proof.ajs ℝ q7 q14 q116)
     have q118 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q119 := Cash.Proof.both _ _ _ _ _ _ _ q74 q118 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q89 q88 _ (@Cash.Proof.normAtom ℝ q7 y.val) (@Cash.Proof.normNeg ℝ _ _ q77 q88 (@Cash.Proof.normAtom ℝ q7 x.val) q86) (@Cash.Proof.aj ℝ _ q89 q88)) q119
     let q121 := Cash.Proof.node q77 q14
     have q122 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q14 q77) (@Cash.Proof.aj ℝ q7 q116 q121)
     have q123 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.node q116 q121)
     have q124 := Cash.Proof.normSub _ _ _ _ _ q117 q120 (Cash.Proof.right1 _ _ _ _ _ q122 q123)
     have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (low x y)
     have q126 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q127 := @Cash.Proof.right1 ℝ _ q77 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) Cash.Proof.z q77 q126 (@Cash.Proof.azr ℝ q7 q77)
     have q128 := Cash.Proof.right1 _ _ _ _ _ q127 (@Cash.Proof.aj ℝ q7 q116 q77)
     have q129 := @Cash.Proof.aj ℝ q7 q28 (Cash.Proof.node q116 q77)
     have q130 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q21 q78) (Cash.Proof.left1 _ _ _ _ _ q128 q129) (@Cash.Proof.aj ℝ _ _ _)
     have q131 := Cash.Proof.right1 _ _ _ _ _ q18 (@Cash.Proof.azr ℝ q7 q78)
     have q132 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q133 := Cash.Proof.right0 _ _ _ _ _ q132 (@Cash.Proof.azl ℝ q7 q77)
     have q134 := @Cash.Proof.right1 ℝ _ q28 (Cash.Proof.node q116 q77) (Cash.Proof.leaf ⟨0, 2, 0⟩ q37) q77 (Cash.Proof.node q28 q77) q133 (@Cash.Proof.aj ℝ q7 q28 q77)
     have q135 := @Cash.Proof.aj ℝ q7 q78 (Cash.Proof.node q28 q77)
     have q140 := fun (q1 : ¬q4 ≤ 2 * η) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ q1) :); have q70 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q20)) =>
       have q65 := (Cash.Proof.hadd _ _ _ _ _ q35 q64 (@Cash.Proof.left1 ℝ _ q21 q20 _ _ _ (@Cash.Proof.both ℝ _ q15 q14 q28 _ _ _ _ q26 (@Cash.Proof.right1 ℝ _ _ _ q14 _ _ q27 q38) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q21 _)) :);
       have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45 q65 q67 :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q68 q48 :); (Cash.Proof.hfalse q69 :) :); have q98 := (Cash.Proof.hadd _ _ _ _ _ q97 q45
       (@Cash.Proof.both ℝ _ _ _ _ _ _ q88 _ (@Cash.Proof.left1 ℝ _ q89 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q89 _)) (@Cash.Proof.left0 ℝ _ _ q88 _ _ q88 q43 (@Cash.Proof.azl ℝ _ q88)) (@Cash.Proof.aj ℝ _ _ q88)) :);
       have q138 := (fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q30)) => have q106 := (Cash.Proof.hadd _ _ _ _ _ q105 q71 (@Cash.Proof.both ℝ _ _ q14 q21 q30 _ q28 _ (@Cash.Proof.aj ℝ _ _ q21)
       (@Cash.Proof.right1 ℝ _ q28 _ q14 _ q28 q27 (@Cash.Proof.azr ℝ _ q28)) (@Cash.Proof.aj ℝ _ _ q28)) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q98 q106 q111 :); have q114 := (fun
       (q96 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q78 q80)) => have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q96 q112 (@Cash.Proof.both ℝ _ q78 q80 q89 _ _ _ _ q85
       (@Cash.Proof.both ℝ _ q15 q77 q28 q88 _ _ _ q26 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q113 :) :); have q115 := (Or.resolve_left (Or.imp q83 q94 (And.right q95)) q114 :);
       have q136 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45 (Cash.Proof.hadd _ _ _ _ _ q71 q125 q130) (Cash.Proof.both _ _ _ _ _ _ _ q131 q134 q135) :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q115 q136
       (@Cash.Proof.both ℝ _ q89 _ q78 _ _ _ _ q74 (@Cash.Proof.both ℝ _ q15 q88 q28 q77 _ _ _ q26 q118 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q137 :) :);
       (Or.elim (Or.imp q24 q33 (And.right q34)) q70 q138 :)
     exact Classical.byContradiction q140)


def dark : C.Move → ℝ
  | .path .. => 1
  | _ => 0

lemma dark_nn (m) : 0 ≤ C.dark m := by cases m <;> simp [dark]

def lit : C.Move → ℝ
  | .plus .. | .minus .. => 1
  | _ => 0

lemma lit_nn (m) : 0 ≤ C.lit m := by cases m <;> simp [lit]

lemma stay_live (μ : Toss C.Move) (h : μ.avg C.dark + μ.avg C.lit < 1) :
    μ .stay ≠ 0 := by
  intro hz
  rw [← Toss.add] at h
  have eq := μ.avg_congr (f := fun m => C.dark m + C.lit m) (g := fun _ => 1)
    (by intro m hm; cases m; contradiction; all_goals simp [dark,lit])
  rw [eq,Toss.const] at h
  exact lt_irrefl _ h

section light

variable [NumberField K]

def baseline : ℝ := ∑ e : C.Edge, C.d e.1 e.2

lemma stay_value (η : ℝ) :
    C.baseline - C.ε/100 ≤
      (C.reservoir K η).solo (cold K) C.P.frozen (.point .stay) := by
  simp only [Game.solo,reservoir,Game.stock,Toss.point_avg,score,add_zero,Air.Q,wires,
    base,map_sum,lineV,Air.send_line]
  have h := C.calibrated.lower
  simp only [net,C.inc,Pi.one_apply,one_smul] at h
  exact h


private def rates : C.Move → C.Edge → ℝ
  | .plus i => fun e => 1 + (if i = e then 1 else 0)
  | .minus i => fun e => 1 - (if i = e then 1 else 0)
  | _ => fun _ => 1

lemma light_value (η : ℝ) (μ : Toss C.Move) (h : μ.avg C.dark = 0) :
    (C.reservoir K η).solo (cold K) C.P.frozen μ + C.ε * μ.avg C.lit ≤
      C.baseline + C.ε/100 := by
  have clear (m) (hm : μ m ≠ 0) : C.dark m = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => smul_nonneg (μ.nn i) (C.dark_nn i))).mp h m (Finset.mem_univ _)
    exact (mul_eq_zero.mp z).resolve_left hm
  let y e := μ.avg (fun m => C.rates m e)
  have hr m e : 0 ≤ C.rates m e ∧ C.rates m e ≤ 2 := by
    cases m <;> dsimp [rates] <;> (try split_ifs) <;> constructor <;> (first
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                                                          have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                                          have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q10 := fun (q1 : @Not (@LE.le ℝ _ 0 1)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                                                                          exact Classical.byContradiction q10)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                          have q6 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                                          have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q11 := fun (q1 : @Not (@LE.le ℝ _ 1 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                                                                          exact Classical.byContradiction q11)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normOne ℝ q2) q3
                                                                          have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                          have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q9
                                                                          have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q13 := fun (q1 : @Not (@LE.le ℝ _ 0 (1 + 1))) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q12 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q10 q11 :); (Cash.Proof.hfalse q12 :)
                                                                          exact Classical.byContradiction q13)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normOne ℝ q3) q4
                                                                          have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6
                                                                          have q10 := fun (q1 : @Not (@LE.le ℝ _ (1 + 1) 2)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q7 q6)
                                                                            (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                          exact Classical.byContradiction q10)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normZero ℝ q2) q3
                                                                          have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                                          have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q11 := fun (q1 : @Not (@LE.le ℝ _ 0 (1 + 0))) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                                                                          exact Classical.byContradiction q11)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normZero ℝ q3) q4
                                                                          have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6
                                                                          have q8 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q12 := fun (q1 : @Not (@LE.le ℝ _ (1 + 0) 2)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q7 q8)
                                                                            (Cash.Proof.negLE _ _ _ q1) :); have q11 := (Cash.Proof.hadd _ _ _ _ _ q9 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q10 :); (Cash.Proof.hfalse q11 :)
                                                                          exact Classical.byContradiction q12)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                                                          have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q3
                                                                          have q6 := Cash.Proof.normNeg _ _ _ q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                          have q10 := fun (q1 : @Not (@LE.le ℝ _ 0 (1 - 1))) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q9 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                          exact Classical.byContradiction q10)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q4
                                                                          have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q7
                                                                          have q9 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q11
                                                                          have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q15 := fun (q1 : @Not (@LE.le ℝ _ (1 - 1) 2)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q8 q9)
                                                                            (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q12 q13 :); (Cash.Proof.hfalse q14 :)
                                                                          exact Classical.byContradiction q15)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                          have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q3 q4
                                                                          have q6 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                                                                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q12 := fun (q1 : @Not (@LE.le ℝ _ 0 (1 - 0))) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q11 := (Cash.Proof.hadd _ _ _ _ _ q9 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q10 :); (Cash.Proof.hfalse q11 :)
                                                                          exact Classical.byContradiction q12)
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q4 q5
                                                                          have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q7
                                                                          have q9 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q13 := fun (q1 : @Not (@LE.le ℝ _ (1 - 0) 2)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q8 q9)
                                                                            (Cash.Proof.negLE _ _ _ q1) :); have q12 := (Cash.Proof.hadd _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q11 :); (Cash.Proof.hfalse q12 :)
                                                                          exact Classical.byContradiction q13))
  have upper := C.calibrated.upper y
    (fun e => μ.ge fun _ => (hr ..).1)
    (fun e => μ.le fun _ => (hr ..).2)

  have stock : μ.avg (C.wires K) = ∑ e, y e • C.lineV K e := by
    have := μ.avg_congr (f := C.wires K)
      (g := fun m => ∑ e, C.rates m e • C.lineV K e)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [wires,rates,base,add_smul,sub_smul,ite_smul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢)

    rw [this]
    simp only [y,Toss.avg, Finset.sum_smul, Finset.smul_sum,smul_eq_mul,mul_smul]
    rw [Finset.sum_comm]

  have s := μ.avg_congr (f := C.score η) (g := fun m =>
      C.baseline - C.ε * C.lit m - ∑ e, C.rates m e * C.d e.1 e.2)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [score,rates,baseline,lit,add_mul,sub_mul,ite_mul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         let q2 := -C.d qi1.1 qi1.2 - C.ε
         let q3 := ∑ e : Edge C, C.d e.1 e.2 - C.ε - (∑ e : Edge C, C.d e.1 e.2 + C.d qi1.1 qi1.2)
         let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre C.ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q6
         have q8 := @Cash.Proof.normAtom ℝ q5 (∑ e : Edge C, C.d e.1 e.2)
         have q9 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (∑ e : Edge C, C.d e.1 e.2) (nat_lit 1) Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
           (Cash.Proof.pre C.ε 1 Cash.Proof.eps))
         have q10 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q5 (C.d qi1.1 qi1.2)) (@Cash.Proof.aj ℝ _ _ _)
         have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (C.d qi1.1 qi1.2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (∑ e : Edge C, C.d e.1 e.2) (nat_lit 1) Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q13 := Cash.Proof.both _ _ _ _ _ _ _ q12 q11 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q14 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps))
         have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (C.d qi1.1 qi1.2) 1 Cash.Proof.eps))
         have q16 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q12 q14) q15
         have q17 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q7 q9) (Cash.Proof.normNeg _ _ _ q10 q13) q16
         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (C.d qi1.1 qi1.2)) q11) q7 (@Cash.Proof.ajs ℝ _ _ _)
         have q19 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre C.ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q20 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (C.d qi1.1 qi1.2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
         have q22 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q21) q21
         have q23 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q22 q4
         have q26 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q18 (@Cash.Proof.normNeg ℝ _ q3 _ _ q17 q21) q21) q24
         have q28 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q29 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q28
         have q31 := fun (q27 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q30 := (Cash.Proof.hadd _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
         have q34 := fun (q1 : ¬q2 = q3) => have q32 := (Or.resolve_left (Or.imp q23 q26 (Cash.Proof.neCases _ _ _ q1)) q31 :); have q33 := (Cash.Proof.hadd _ _ _ _ _ q32 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
           (Cash.Proof.hfalse q33 :)
         exact Classical.byContradiction q34))
  have split :
      μ.avg (fun m => ∑ e, C.rates m e * C.d e.1 e.2) = ∑ e, y e * C.d e.1 e.2 := by
    simp only [y,Toss.avg,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [Toss.sub,Toss.sub,Toss.const,Toss.mul,split] at s

  simp only [Game.solo,Game.stock,reservoir,Air.Q,s,stock,map_sum,map_smul,lineV,Air.send_line]
  change C.P.cold.Q (net ℂ (@Sum.inl C.V C.H) y) + _ + _ ≤ _
  rw [← C.inc]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Session.Q (Market.cold C.P) (net ℂ C.P.inc y)
   let q3 := Toss.avg μ (lit C)
   let q4 := ∑ e, y e * C.d e.1 e.2
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 100) q7
   let q9 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) q8 q10
   let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.leaf ⟨1, 0, 99⟩ q9
   have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Eq.trans (@Cash.Rules.div_rule ℝ q6 C.ε 100) q11) (@Cash.Proof.ajs ℝ q6 q13 q14)
   let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q20 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q19 q14) q13
   have q21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q14 q19) q20
   have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q21) upper
   have q23 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.ε _ _ _ 1 q23) rfl
   have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) (@Cash.Proof.normAtom ℝ q6 q3) q24
   let q26 := Cash.Proof.pre C.ε 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q27 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (baseline C)) (Cash.Proof.normNeg _ _ _ q25 q27) (@Cash.Proof.ajs ℝ _ _ _)
   have q29 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q31 := @Cash.Proof.normNeg ℝ _ q4 q13 q30 (@Cash.Proof.normAtom ℝ q6 q4) q29
   let q32 := Cash.Proof.pre (baseline C) 1 Cash.Proof.eps
   have q33 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q30
   have q34 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q30)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q28 q31 (Cash.Proof.left1 _ _ _ _ _ q33 q34)
   have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := Cash.Proof.normAdd _ _ _ _ _ q36 q25 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (baseline C)) (Eq.trans (@Cash.Rules.div_rule ℝ q6 C.ε 100) q11) (@Cash.Proof.ajs ℝ _ _ q14)
   have q39 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
   have q40 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q43 := @Cash.Proof.aj ℝ q6 q42 (Cash.Proof.leaf ⟨0, 1, 99⟩ q9)
   have q44 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) Cash.Proof.z q30 q40 (@Cash.Proof.azl ℝ q6 q30)
   have q45 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q42 (Cash.Proof.leaf ⟨0, 1, 99⟩ q9)) q30
   have q46 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q38 q41) (Cash.Proof.both _ _ _ _ _ _ _ q43 q44 q45)
   have q49 := fun (q1 : ¬q2 + (baseline C - C.ε * q3 - q4) + C.ε * q3 ≤ baseline C + C.ε / 100) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q48 := (Cash.Proof.hadd _ _ _ _ _ q22 q47 (@Cash.Proof.both ℝ _ _ q13 _ q30 _ _ _ (@Cash.Proof.both ℝ _ q19 q14 q42 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q29
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q48 :)
   exact Classical.byContradiction q49)

end light


def lengthMove : C.Move → ℝ
  | .path x y => |C.posn x - C.posn y|
  | _ => 0

def touch : C.Move → ℝ
  | .path x y => C.reaches x y
  | _ => 0

def crosses (r : ℝ) (x y : C.Node) : ℝ :=
  if (C.posn x < r ↔ C.posn y < r) then 0 else 1

def cross (r : ℝ) : C.Move → ℝ
  | .path x y => C.crosses r x y
  | _ => 0

lemma cross_top : C.cross C.A = C.touch := by
  have p x : C.posn x < C.A ↔ x ≠ .stop := by
    cases x with
    | core x => simp [posn,(C.core_range x).2]
    | stop => simp [posn]
    | start => simp [posn,C.Apos]
  funext m; cases m <;> simp [cross,touch,crosses,reaches,p,not_iff_not]

section
open MeasureTheory Set


lemma crossIntegral (m : C.Move) :
    IntegrableOn (fun r => C.cross r m) (Ioc 0 C.A) ∧
    (∫ r in Ioc 0 C.A, C.cross r m) = C.lengthMove m := by
  cases m <;> try solve | simp [cross,lengthMove]
  case path x y =>
    have bounds (z : C.Node) : C.posn z ∈ Icc 0 C.A := by
      cases z with
      | core v => exact ⟨(C.core_range v).1.le,(C.core_range v).2.le⟩
      | start => exact ⟨le_rfl,C.Apos.le⟩
      | stop => exact ⟨C.Apos.le,le_rfl⟩
    let s := Ioc (min (C.posn x) (C.posn y)) (max (C.posn x) (C.posn y))
    have sub : s ⊆ Ioc 0 C.A := Ioc_subset_Ioc (le_min (bounds x).1 (bounds y).1)
      (max_le (bounds x).2 (bounds y).2)
    have e : (fun r => C.cross r (.path x y)) = s.indicator (fun _ => 1) := by
      funext r
      simp only [cross,crosses,s,indicator,mem_Ioc]
      grind
    rw [e]
    refine ⟨(integrable_const _).indicator measurableSet_Ioc,?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub, setIntegral_const]
    simp [s,lengthMove]

    rcases le_total (C.posn x) (C.posn y) with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C x)) q3
                                                          have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps))
                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C y)) q4 q5
                                                          have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
                                                          have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                          have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C y)) q9
                                                          have q11 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps))
                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C x)) q10 q11
                                                          have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                            (posn C x) 1 Cash.Proof.eps)))
                                                          have q16 := fun (q1 : ¬posn C x - posn C y ≤ 0) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q8 q13) (Cash.Proof.negLE _ _ _ q1) :);
                                                            have q15 := (Cash.Proof.hadd _ _ _ _ _ q7 q14 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                            (Cash.Proof.hfalse q15 :)
                                                          exact Classical.byContradiction q16))]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := posn C y - posn C x
       let q3 := -(posn C x - posn C y)
       let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (posn C y)) q6
       have q8 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps))
       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (posn C x)) q7 q8
       have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (posn C y)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (posn C x)) q10) (@Cash.Proof.ajs ℝ _ _ _)
       have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q15 := Cash.Proof.both _ _ _ _ _ _ _ q14 q6 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
       have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg _ q5 _ _ _ q9 q12) (Cash.Proof.normNeg _ _ _ q13 q15) q15
       have q17 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q16 q4
       have q20 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q13 (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normNeg _ q5 _ _ _ q9 q12) q15) q15) q18
       have q22 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q23 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q22
       have q25 := fun (q21 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q21 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
       have q28 := fun (q1 : ¬q2 = q3) => have q26 := (Or.resolve_left (Or.imp q17 q20 (Cash.Proof.neCases _ _ _ q1)) q25 :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q26 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
         (Cash.Proof.hfalse q27 :)
       exact Classical.byContradiction q28)
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C y)) q3
                                                        have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps))
                                                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (posn C x)) q4 q5
                                                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
                                                        have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (posn C x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                        have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (posn C y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                          (posn C x) 1 Cash.Proof.eps)))
                                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q6 q10) q11
                                                        have q15 := fun (q1 : ¬0 ≤ posn C x - posn C y) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                          (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q13 q10) :)
                                                        exact Classical.byContradiction q15))]

lemma cut (μ : Toss C.Move) :
    ∃ r ∈ Ioc 0 C.A,
      C.A * μ.avg (C.cross r) ≤ μ.avg C.lengthMove ∧
      μ.avg (C.cross r) ≤ μ.avg C.touch := by
  by_cases h : C.A * μ.avg C.touch ≤ μ.avg C.lengthMove
  · exact ⟨C.A,⟨C.Apos,le_rfl⟩,by rw [cross_top]; exact h,by rw [cross_top]⟩
  have hi (m) : Integrable (fun r => μ m • C.cross r m) (volume.restrict (Ioc 0 C.A)) :=
    (C.crossIntegral m).1.const_mul _
  have ht : IntegrableOn (fun r => μ.avg (C.cross r)) (Ioc 0 C.A) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ r in Ioc 0 C.A, μ.avg (C.cross r)) = μ.avg C.lengthMove := by
    unfold Toss.avg
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul, (C.crossIntegral i).2]
  obtain ⟨r,hr,b⟩ := exists_le_setAverage (by simp [C.Apos]) (by simp) ht
  rw [setAverage_eq,he] at b
  simp [C.Apos.le] at b
  exact ⟨r,hr,by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Toss.avg μ (cross C r)
                  let q3 := Toss.avg μ (lengthMove C)
                  let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q6 := Cash.Proof.pre (A C) 1 Cash.Proof.eps
                  have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q7
                  have q9 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                  have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 q9
                  have q12 := fun (q4 : A C = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
                  have q14 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) (@Cash.Proof.normAtom ℝ q5 (A C)) (@Cash.Proof.normAtom ℝ q5 ((A C)⁻¹))
                  let q15 := Cash.Proof.pre (A C)⁻¹ 1 Cash.Proof.eps
                  have q16 := Cash.Proof.preL (A C) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                  have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q14 q17
                  let q19 := Cash.Proof.pre (A C) 1 q15
                  have q20 := @Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj ℝ _ _ _)
                  have q23 := fun (q13 : A C * (A C)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q13
                  have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (A C)))
                  have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q27 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                  have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q26 q27
                  have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@Apos S C)
                  have q30 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
                  have q33 := Or.resolve_left (Or.imp q12 q23 (And.right (And.right q24))) q32
                  let q34 := Cash.Proof.pre q3 1 Cash.Proof.eps
                  have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q34) rfl
                  have q36 := @Cash.Proof.preR ℝ _ q3 q19 Cash.Proof.eps q19 1 (@Cash.Proof.epsR ℝ q5 q19)
                  have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 (@Eq.refl Bool true)
                  let q38 := Cash.Proof.pre q3 1 q19
                  have q39 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                  have q40 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q35 q37 q39)
                  have q41 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q15)
                  have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                  have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ((A C)⁻¹)) (@Cash.Proof.normAtom ℝ q5 q3) q42
                  let q44 := Cash.Proof.pre q2 1 Cash.Proof.eps
                  have q45 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q45
                  have q47 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q15)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                  have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q46 q47) b
                  have q49 := Cash.Proof.preL (A C) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q44)
                  have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                  have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q16) (@Eq.refl Bool true)
                  let q52 := Cash.Proof.pre (A C) 1 q44
                  have q53 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                  have q54 := Cash.Proof.hmul _ _ _ _ _ q29 q48 (Cash.Proof.mulR _ _ _ _ _ _ q50 q51 q53)
                  have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                  let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                  have q57 := @Cash.Proof.normMul ℝ _ (A C) q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q56 (@Cash.Proof.normAtom ℝ q5 (A C)) (@Cash.Proof.normAtom ℝ q5 q2) q55
                  have q58 := @Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q58
                  have q60 := @Cash.Proof.aj ℝ q5 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                  have q64 := fun (q1 : ¬A C * q2 ≤ q3) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q57 q59 q60) (Cash.Proof.negLE _ _ _ q1) :);
                    have q62 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q54 q61 (@Cash.Proof.right0 ℝ _ q56 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q56 _ _ (@Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                    (@Cash.Proof.aj ℝ _ _ _)) :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q62 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) q58
                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q63 :)
                  exact Classical.byContradiction q64),by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := Toss.avg μ (touch C)
                                                           let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           let q5 := Cash.Proof.pre (A C) 1 Cash.Proof.eps
                                                           have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (A C)) q6
                                                           let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q7 (@Cash.Proof.azl ℝ q4 q8)
                                                           have q11 := fun (q3 : A C = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q9 q3
                                                           have q13 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (A C)) (@Cash.Proof.normAtom ℝ q4 (A C)) (@Cash.Proof.normAtom ℝ q4 ((A C)⁻¹))
                                                           let q14 := Cash.Proof.pre (A C)⁻¹ 1 Cash.Proof.eps
                                                           have q15 := Cash.Proof.preL (A C) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q14)
                                                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                           have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (A C)) q13 q16
                                                           let q18 := Cash.Proof.pre (A C) 1 q14
                                                           have q19 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.aj ℝ _ _ _)
                                                           have q22 := fun (q12 : A C * (A C)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q12
                                                           have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (A C)))
                                                           have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                           have q26 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                           have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (A C)) q25 q26
                                                           have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Apos S C)
                                                           have q29 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q31 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q28 q29)
                                                           have q32 := Or.resolve_left (Or.imp q11 q22 (And.right (And.right q23))) q31
                                                           let q33 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                           have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q33) rfl
                                                           have q35 := @Cash.Proof.preR ℝ _ q2 q18 Cash.Proof.eps q18 1 (@Cash.Proof.epsR ℝ q4 q18)
                                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
                                                           let q37 := Cash.Proof.pre q2 1 q18
                                                           have q38 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                                                           have q39 := Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q38)
                                                           have q40 := @Cash.Proof.normAtom ℝ q4 (Toss.avg μ (cross C r))
                                                           have q41 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q41
                                                           let q43 := Cash.Proof.pre (Toss.avg μ (cross C r)) 1 Cash.Proof.eps
                                                           have q44 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                           have q46 := @Cash.Proof.normAtom ℝ q4 (Toss.avg μ (lengthMove C))
                                                           let q47 := Cash.Proof.pre (Toss.avg μ (lengthMove C)) 1 Cash.Proof.eps
                                                           have q48 := Cash.Proof.preL ((A C)⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q47)
                                                           have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                           have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((A C)⁻¹)) q46 q49
                                                           have q51 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           let q52 := Cash.Proof.pre (A C)⁻¹ 1 q47
                                                           have q53 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                           have q54 := Cash.Proof.normSub _ _ _ _ _ q50 (Cash.Proof.normNeg _ _ _ q40 q51) q53
                                                           have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 b
                                                           have q59 := fun (q57 : 0 < (A C)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q13 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                                             (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q57
                                                           have q62 := fun (q60 : A C ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 q60
                                                           have q65 := fun (q63 : Cash.Proof.Holds Cash.Proof.Kind.ge q8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q63 q28 q29)
                                                           have q66 := Or.resolve_right (Or.imp q59 q62 (And.left q23)) q65
                                                           have q67 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                                           have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                           have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (A C)) (@Cash.Proof.normAtom ℝ q4 q2) q68
                                                           have q70 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q71 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q5)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
                                                           have q72 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q46 q70) q71
                                                           have q73 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.negLE _ _ _ h)
                                                           have q74 := Cash.Proof.preR (A C) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q14)
                                                           have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q74) (@Eq.refl Bool true)
                                                           have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q48 rfl
                                                           have q77 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                                                           have q78 := Cash.Proof.hmul _ _ _ _ _ q66 q73 (Cash.Proof.mulR _ _ _ _ _ _ q75 q76 q77)
                                                           have q81 := fun (q1 : ¬Toss.avg μ (cross C r) ≤ q2) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q40 q42 q44)
                                                             (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q45 q55 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q51 (@Cash.Proof.azl ℝ _ _))
                                                             (@Cash.Proof.aj ℝ _ _ _)) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q56 q78 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                             (@Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q79
                                                             (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
                                                           exact Classical.byContradiction q81)⟩

end


/-- Collapse hidden sites to anchors. -/
def foldSite (r : ℝ) : C.Site → C.Site
  | .inl x => .inl x
  | .inr x => if C.posn (.core x) < r then .inl C.L else .inl C.U

lemma fold_pin {r} (h : r ∈ Set.Ioc 0 C.A) (x : C.Node) :
    C.foldSite r (C.pin x) =
      if C.posn x < r then .inl C.L else .inl C.U := by
  cases x <;> simp [foldSite,pin,posn,h.1,not_lt.mpr h.2]

abbrev ColdPrice := QPrice C.Site (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0

lemma dist_fold (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (x y : C.Node) :
    p.dist (C.foldSite r (C.pin x)) (C.foldSite r (C.pin y)) =
      C.crosses r x y * p.dist (.inl C.L) (.inl C.U) := by
  have hp z : p.dist z z = 0 := by simp [p.dist_eq,p.width_singleton_na]
  rw [fold_pin _ h,fold_pin _ h]
  by_cases hx : C.posn x < r <;> by_cases hy : C.posn y < r <;>
    simp [hx,hy,crosses,hp]
  exact p.dist_comm ..

section

variable (t : unitInterval)

/-- Replace all path moves, fraction t by removing a visible anchor cable,
remainder by staying. -/
def relay : C.Move → Toss C.Move
  | .path .. => (Toss.point (.minus C.anchor)).blend (.point .stay) t t.prop.1 t.prop.2
  | m => .point m


lemma relay_dark (m) : (C.relay t m).avg C.dark = 0 := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,dark]

lemma relay_lit (m) : C.lit m ≤ (C.relay t m).avg C.lit := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lit]
  exact t.prop.1

lemma relay_score (m) (η) :
    (C.relay t m).avg (C.score η) =
      C.score η m + C.lengthMove m + η * C.dark m - C.A * (C.touch m - t.val * C.dark m) := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lengthMove,score,touch,dark,anchor,length]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := t.val
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := q2 * (2 * C.R - C.ε)
   let q5 := reaches C qi1 qi2
   let q6 := |posn C qi1 - posn C qi2|
   let q7 := A C * (q5 - q2)
   let q8 := A C * q5 - q6 - η + q6 + η - q7
   let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := Cash.Proof.pre C.R 1 Cash.Proof.eps
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q11) rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 C.R) q12
   let q14 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 C.ε) q15
   have q17 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   let q18 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q19 := Cash.Proof.preL C.ε _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
   have q21 := Cash.Proof.preL C.R _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q18)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
   let q23 := Cash.Proof.pre C.ε 1 q18
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   let q25 := Cash.Proof.pre C.R 1 q18
   let q26 := Cash.Proof.leaf ⟨2, 0, 0⟩ q25
   have q27 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.ajs ℝ q10 q24 q26)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) (@Cash.Proof.normAtom ℝ q10 q5) q27
   let q29 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf ℝ q10 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) q30
   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   have q33 := @Cash.Proof.aj ℝ q10 q26 (Cash.Proof.node q24 q32)
   have q34 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q24 q32) q33
   have q35 := Cash.Proof.normSub (A C * q5) _ _ _ _ q28 q31 q34
   have q36 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre η 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 η) q36
   have q38 := Cash.Proof.normSub _ _ _ _ _ q35 q37 (@Cash.Proof.ajs ℝ _ _ _)
   have q39 := @Cash.Proof.cLeaf ℝ q10 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.left1 ℝ _ q24 q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) Cash.Proof.z q24 q39 (@Cash.Proof.azr ℝ q10 q24)
   have q41 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q10 q26 q24)
   have q42 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre η 1 Cash.Proof.eps)) (Cash.Proof.node q26 q24)
   have q43 := Cash.Proof.normAdd _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q10 q6) (Cash.Proof.left1 _ _ _ _ _ q41 q42)
   have q44 := Cash.Proof.normAdd _ _ _ _ _ q43 (@Cash.Proof.normAtom ℝ q10 η) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
   have q45 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q14)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q47 := Cash.Proof.pre q2 1 q14
   have q48 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q24
   have q49 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q11)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q49 rfl
   let q51 := Cash.Proof.pre q2 1 q11
   have q52 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ q51) q26
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q46 q20 q48) (Cash.Proof.mulR _ _ _ _ _ _ q50 q22 q52) (@Cash.Proof.ajs ℝ _ _ _)
   have q54 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) (@Cash.Proof.normSub ℝ _ q5 q2 _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ _ q2)
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q53
   have q55 := @Cash.Proof.cLeaf ℝ q10 q25 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q10 q51 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q57 := @Cash.Proof.both ℝ _ q26 (Cash.Proof.leaf ⟨0, 2, 0⟩ q51) (Cash.Proof.leaf ⟨0, 2, 0⟩ q25) (Cash.Proof.leaf ⟨2, 0, 0⟩ q51) Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q58 := @Cash.Proof.cLeaf ℝ q10 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf ℝ q10 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.both ℝ _ q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) Cash.Proof.z Cash.Proof.z Cash.Proof.z q58 q59 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q57 q60 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q62 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg q7 _ _ q54 q61) (@Cash.Proof.both ℝ _ q26 q24 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q26 _ _ q55 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ q24 _ _ q58
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q63 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q14)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   have q65 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q11)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q65 rfl
   have q67 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (Cash.Proof.leaf ⟨2, 0, 0⟩ q51)
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (@Cash.Proof.normAtom ℝ q10 C.R) q12) q16 q17)
     (Cash.Proof.mulR _ _ _ _ _ _ q64 q66 q67)
   have q69 := @Cash.Proof.cLeaf ℝ q10 q51 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q10 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (Cash.Proof.leaf ⟨0, 2, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70
     (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q72 := Cash.Proof.normSub _ _ _ _ _ q62 (Cash.Proof.normNeg _ _ _ q68 q71) q71
   have q73 := fun (q9 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q8) => Cash.Proof.certify _ _ _ _ q72 q9
   have q76 := fun (q74 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q8 _ _ _ q68 (@Cash.Proof.normNeg ℝ _ q8 _ _ q62 q71) q71) q74
   have q78 := @Cash.Proof.mzl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q79 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q10) q78
   have q81 := fun (q77 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q80 := (Cash.Proof.hadd _ _ _ _ _ q77 q79 (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :); (Cash.Proof.hfalse q80 :)
   have q84 := fun (q1 : ¬q4 = q8) => have q82 := (Or.resolve_left (Or.imp q73 q76 (Cash.Proof.neCases _ _ _ q1)) q81 :); have q83 := (Cash.Proof.hadd _ _ _ _ _ q82 (@Cash.Proof.hz ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :);
     (Cash.Proof.hfalse q83 :)
   exact Classical.byContradiction q84)

variable [NumberField K]

def cool : Bundle C.Site K →ₗ[ℝ] Stock (Goods C.Site ℂ) := ship (cold K).embed

lemma cool_line (x y) : C.cool (line K x y) = cable ℂ x y :=
  (cold K).send_line ..

lemma fold_lineV (r e) :
    ship (PF.name (C.foldSite r)) (C.cool (C.lineV K e)) = C.cool (C.lineV K e) := by
  rw [lineV,cool_line,name_cable]; rfl

lemma fold_base (r) :
    ship (PF.name (C.foldSite r)) (C.cool (C.base K)) = C.cool (C.base K) := by
  simp only [base,map_sum,fold_lineV]


lemma relay_bill (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (m) :
    bill (value p) (ship (PF.name (C.foldSite r)) (C.cool (C.wires K m))) =
      bill (value p) (C.cool ((C.relay t m).avg (C.wires K))) +
        p.dist (.inl C.L) (.inl C.U) * (C.cross r m - C.touch m + t.val * C.dark m) := by
  cases m <;> simp only [relay,Toss.blend_avg,Toss.point_avg,wires,map_add,map_smul,map_sub,
    fold_lineV,fold_base,touch,cross,dark,smul_eq_mul,mul_zero,add_zero,sub_zero]
  simp only [lineV,cool_line,name_cable,value_cable,dist_fold _ p h,anchor]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := DFunLike.coe (bill (value p)) (DFunLike.coe (cool C) (base K C))
   let q3 := reaches C qi3 qi4
   let q4 := QPrice.dist p (Sum.inl (L C)) (Sum.inl (U C))
   let q5 := crosses C r qi3 qi4
   let q6 := q2 - q3 * q4 + q5 * q4
   let q7 := t.val * (q2 - q4) + (1 - t.val) * q2 + q4 * (q5 - q3 + t.val * 1)
   let q9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre t.val 1 Cash.Proof.eps
   have q11 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q13 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   let q15 := Cash.Proof.pre q4 1 q10
   let q16 := Cash.Proof.pre q2 1 q10
   have q17 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t.val) (@Cash.Proof.normSub ℝ _ q2 q4 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ q4 _ _ (@Cash.Proof.normAtom ℝ _ q4)
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q12 q14 q17)
   have q19 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 t.val) q19
   have q21 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) q20 q21
   let q23 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q23) (@Eq.refl Bool true)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q27 := @Cash.Proof.ajs ℝ q9 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q28 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q9 q2) (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q27)
   have q29 := Cash.Proof.normAdd _ _ _ _ _ q18 q28 (@Cash.Proof.both ℝ _ _ _ _ q26 _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ q26) (@Cash.Proof.azl ℝ _ _))
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t.val) (@Cash.Proof.normOne ℝ q9) q30
   have q32 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q32
   let q34 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q33 (@Cash.Proof.ajs ℝ q9 q35 q36)
   have q38 := @Cash.Proof.aj ℝ q9 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q39 := @Cash.Proof.aj ℝ q9 q36 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))
   have q40 := Cash.Proof.normAdd _ _ _ _ _ q37 q31 (Cash.Proof.left1 _ _ _ _ _ q38 q39)
   have q41 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q34)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   let q45 := Cash.Proof.pre q4 1 q34
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj ℝ q9 q46 q47)
   let q49 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q50 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q49)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q50 (@Eq.refl Bool true)
   let q52 := Cash.Proof.pre q3 1 q49
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q54 := @Cash.Proof.aj ℝ q9 q53 (Cash.Proof.node q46 q47)
   have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q40 (Cash.Proof.mulR _ _ _ _ _ _ q51 q48 q54)
   have q56 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.right1 ℝ _ q46 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) Cash.Proof.z q46 q56 (@Cash.Proof.azr ℝ q9 q46)
   have q58 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.aj ℝ q9 q46 q26)
   have q59 := @Cash.Proof.aj ℝ q9 q53 (Cash.Proof.node q46 q26)
   have q60 := Cash.Proof.normAdd _ _ _ _ _ q29 q55 (Cash.Proof.right1 _ _ _ _ _ q58 q59)
   have q61 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q49 q49 1 (@Cash.Proof.epsL ℝ q9 q49)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
   have q63 := @Cash.Proof.normMul ℝ _ q3 q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (@Cash.Proof.normAtom ℝ q9 q3) (@Cash.Proof.normAtom ℝ q9 q4) q62
   have q64 := @Cash.Proof.cLeaf ℝ q9 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := @Cash.Proof.normNeg ℝ _ (q3 * q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q53 q63 q64
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q65 (@Cash.Proof.ajs ℝ q9 q26 q53)
   have q67 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q34)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q69 := @Cash.Proof.normMul ℝ _ q5 q4 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q46 (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ q9 q4) q68
   have q70 := Cash.Proof.normAdd _ _ _ _ _ q66 q69 (@Cash.Proof.left1 ℝ _ q53 q26 q46 _ _ (@Cash.Proof.ajs ℝ _ q26 q46) q59)
   have q71 := @Cash.Proof.cLeaf ℝ q9 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.cLeaf ℝ q9 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf ℝ q9 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := @Cash.Proof.both ℝ _ q46 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q45) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q73 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q71 q74 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q76 := Cash.Proof.normSub _ _ _ _ _ q60 (Cash.Proof.normNeg _ _ _ q70 q75) q75
   have q77 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q76 q8
   have q80 := fun (q78 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q7 _ _ _ q70 (@Cash.Proof.normNeg ℝ _ q7 _ _ q60 q75) q75) q78
   have q82 := @Cash.Proof.mzl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q83 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q9) q82
   have q85 := fun (q81 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q84 := (Cash.Proof.hadd _ _ _ _ _ q81 q83 (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :); (Cash.Proof.hfalse q84 :)
   have q88 := fun (q1 : ¬q6 = q7) => have q86 := (Or.resolve_left (Or.imp q77 q80 (Cash.Proof.neCases _ _ _ q1)) q85 :); have q87 := (Cash.Proof.hadd _ _ _ _ _ q86 (@Cash.Proof.hz ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z) :);
     (Cash.Proof.hfalse q87 :)
   exact Classical.byContradiction q88)

lemma relay_stock (μ : Toss C.Move) {r} (h : r ∈ Set.Ioc 0 C.A)
    (ht : t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r)) :
    (cold K).Q C.P.frozen (μ.avg (C.wires K)) ≤
      (cold K).Q C.P.frozen ((μ.bind (C.relay t)).avg (C.wires K)) := by
  have nn (ν : Toss C.Move) : 0 ≤ C.cool (ν.avg (C.wires K)) :=
    ship_nn _ ((C.reservoir K 0).stock_nn ν)
  have map : C.foldSite r ∘ C.P.inc = C.P.inc := by rw [C.inc]; rfl
  refine (C.P.cold.Q_collapse (nn μ) _ map).trans
    (C.P.cold.mono (ship_nn _ (nn μ)) (nn (μ.bind (C.relay t))) ?_)

  intro p
  change C.ColdPrice at p
  change bill (value p) (ship _ (C.cool (μ.avg _))) ≤
    bill (value p) (C.cool ((μ.bind _).avg (C.wires K)))
  -- expected bill after fold equals relay
  rw [Toss.linear,Toss.linear,Toss.linear]
  simp_rw [relay_bill _ t p h]
  rw [Toss.add,Toss.mul,Toss.add,Toss.sub,Toss.mul,ht]
  rw [sub_add_sub_cancel ..,sub_self,mul_zero,add_zero,Toss.bind_avg,← Toss.linear,← Toss.linear]

end

variable [NumberField K]

lemma surface (μ : Toss C.Move) (η : ℝ) :
    ∃ ν : Toss C.Move, ν.avg C.dark = 0 ∧ μ.avg C.lit ≤ ν.avg C.lit ∧
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η * μ.avg C.dark ≤
        (C.reservoir K η).solo (cold K) C.P.frozen ν := by
  obtain ⟨r,h,hlo,hhi⟩ := C.cut μ
  have cr : 0 ≤ μ.avg (C.cross r) := by
    apply μ.ge
    intro m; cases m <;> simp [cross,crosses]
    split <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                  have q4 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q3 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                  have q7 := fun (q1 : @Not (@LE.le ℝ _ 0 0)) => have q5 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q4 (Cash.Proof.negLE _ _ _ q1) :); have q6 := (Cash.Proof.hadd _ _ _ _ _ q5 (@Cash.Proof.hz ℝ q2)
                    (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q6 :)
                  exact Classical.byContradiction q7)
               | (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                  have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                  have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q10 := fun (q1 : @Not (@LE.le ℝ _ 0 1)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2
                    (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                  exact Classical.byContradiction q10))
  have toc : μ.avg C.touch ≤ μ.avg C.dark := by
    apply μ.mono
    intro m; cases m <;> simp [touch,dark]
    exact (C.reaches_bounds ..).2

  obtain ⟨t,ht⟩ : ∃ t : unitInterval,
      t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r) := by
    rcases le_or_gt (μ.avg C.dark) 0 with e|e
    · exact ⟨0, by change 0 * _ = _; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := 0 * Toss.avg μ (dark C)
                                      let q3 := Toss.avg μ (touch C) - Toss.avg μ (cross C r)
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) cr
                                      let q6 := Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps
                                      have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) q7
                                      have q9 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q8 q9
                                      have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 e
                                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) (@Cash.Proof.mzl ℝ _ _))
                                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q14 := @Cash.Proof.normAtom ℝ q4 (Toss.avg μ (cross C r))
                                      let q15 := Cash.Proof.pre (Toss.avg μ (cross C r)) 1 Cash.Proof.eps
                                      have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q17 := Cash.Proof.pre (Toss.avg μ (touch C)) 1 Cash.Proof.eps
                                      let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                      let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (touch C))) (Cash.Proof.normNeg _ _ _ q14 q16) (@Cash.Proof.ajs ℝ q4 q18 q19)
                                      have q21 := Cash.Proof.normSub _ _ _ _ _ q20 q13 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q19 q18))
                                      have q22 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q21 q12
                                      have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) (@Cash.Proof.mzl ℝ _ _)
                                      have q25 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q26 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      let q28 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                      have q29 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q20 q27) (@Cash.Proof.azl ℝ q4 q28)
                                      have q30 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q29 q23
                                      have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 hhi
                                      have q33 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q34 := Cash.Proof.both _ _ _ _ _ _ _ q16 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q36 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.gt q28) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q31 q32 q34)
                                      have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) (@Cash.Proof.normNeg ℝ _ _ q18 _ (@Cash.Proof.normAtom ℝ q4
                                        (Toss.avg μ (touch C))) q26) (@Cash.Proof.ajs ℝ _ _ _)) toc
                                      have q40 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q41 := @Cash.Proof.left1 ℝ _ q19 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) Cash.Proof.z q19 q26 (@Cash.Proof.azr ℝ q4 q19)
                                      have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q40 (@Cash.Proof.azr ℝ q4 q19)
                                      have q45 := fun (q1 : ¬q2 = q3) => have q37 := (Or.resolve_right (Or.imp q22 q30 (Cash.Proof.neCases _ _ _ q1)) q36 :); have q38 := (Cash.Proof.hadd _ _ _ _ _ q11 q37 (@Cash.Proof.ajs ℝ _ _ _) :);
                                        have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q39 q42 :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q5 q43 q16 :); (Cash.Proof.hfalse q44 :)
                                      exact Classical.byContradiction q45)⟩
    exact ⟨⟨(_ - _) / μ.avg C.dark,by constructor <;> (first
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Toss.avg μ (dark C)
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q4 := @Cash.Proof.normAtom ℝ q3 (Toss.avg μ (cross C r))
                                                          have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Toss.avg μ (cross C r)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg μ (touch C)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Toss.avg μ
                                                            (cross C r)) 1 Cash.Proof.eps))
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg μ (touch C))) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                          have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 hhi
                                                          have q11 := fun (q9 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q9
                                                          have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q13
                                                          have q15 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q14 q15
                                                          have q18 := fun (q12 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q12
                                                          have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
                                                          have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) e
                                                          have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q24 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) => Cash.Proof.hfalse
                                                            (Cash.Proof.hadd _ _ _ _ _ q20 q21 q22)
                                                          have q25 := Or.resolve_right (Or.imp q11 q18 (And.left q19)) q24
                                                          have q26 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                                          have q27 := Cash.Proof.preL (Toss.avg μ (cross C r)) _ _ _ 1 q26
                                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                          have q29 := Cash.Proof.preL (Toss.avg μ (touch C)) _ _ _ 1 q26
                                                          have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                          have q31 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Toss.avg μ (cross C r)) 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                            (Cash.Proof.pre (Toss.avg μ (touch C)) 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))
                                                          have q32 := Cash.Proof.hmul _ _ _ _ _ q8 q25 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31)
                                                          have q33 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ q2) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ q7 (@Cash.Proof.normAtom ℝ _ _) (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31))
                                                          have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Toss.avg μ (touch C)) 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q35 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Toss.avg μ (cross C r)) 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q33 q36) (@Cash.Proof.azl ℝ _ _)
                                                          have q40 := fun (q1 : ¬0 ≤ (Toss.avg μ (touch C) - Toss.avg μ (cross C r)) / q2) => have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                            have q39 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q32 q38 q36 :); (Cash.Proof.hfalse q39 :)
                                                          exact Classical.byContradiction q40)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Toss.avg μ (touch C)
                                                          let q3 := Toss.avg μ (cross C r)
                                                          let q4 := Toss.avg μ (dark C)
                                                          let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) cr
                                                          let q8 := q4⁻¹
                                                          have q10 := fun (q7 : 0 < q8) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q7
                                                          let q12 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                          have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q13
                                                          let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q14 (@Cash.Proof.azl ℝ q5 q15)
                                                          have q18 := fun (q11 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 q11
                                                          have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q4))
                                                          have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) e
                                                          have q22 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q24 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge q15) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q21 q22)
                                                          have q25 := Or.resolve_right (Or.imp q10 q18 (And.left q19)) q24
                                                          let q26 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                          have q27 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
                                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                          have q29 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q29
                                                          let q31 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                          have q32 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                          have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q30 q32
                                                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                                          have q35 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
                                                          have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                                          let q37 := Cash.Proof.pre q2 1 q26
                                                          have q38 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q26)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
                                                          have q39 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q5 q8) (Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q38)
                                                          have q40 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q40
                                                          have q42 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q4) q39) q41 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                          have q44 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q44
                                                          have q46 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                                          have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q45 q46
                                                          have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 toc
                                                          have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                                                          have q50 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
                                                          have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                                          let q52 := Cash.Proof.pre q4 1 q26
                                                          have q53 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                                                          have q54 := Cash.Proof.hmul _ _ _ _ _ q48 q25 (Cash.Proof.mulL _ _ _ _ _ _ q51 q49 q53)
                                                          have q57 := fun (q55 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q55
                                                          have q59 := @Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 q8) q51
                                                          have q61 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                                                          have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q60 q59) q61
                                                          have q64 := fun (q58 : q4 * q8 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 q58
                                                          have q67 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.eq q15) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q15 _ _ q65 q21 q22)
                                                          have q68 := Or.resolve_left (Or.imp q57 q64 (And.right (And.right q19))) q67
                                                          have q69 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q54 q68 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) q59 (@Cash.Proof.azr ℝ _ _))
                                                          have q72 := fun (q1 : ¬(q2 - q3) / q4 ≤ 1) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                            have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q43 q69 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                            (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                            (Cash.Proof.hmul _ _ _ _ _ q6 q25 q28) q70 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q71 :)
                                                          exact Classical.byContradiction q72))⟩, div_mul_cancel₀ _ e.ne'⟩
  refine ⟨μ.bind (C.relay t), ?_,?_,?_⟩
  · simp only [Toss.bind_avg, relay_dark, Toss.const]
  · rw [Toss.bind_avg]
    exact μ.mono (C.relay_lit t)
  · dsimp only [Game.solo,Game.stock,reservoir]
    rw [add_assoc]
    apply add_le_add (C.relay_stock _ _ h ht)
    simp only [Toss.bind_avg, relay_score,Toss.sub,Toss.add,Toss.mul,ht]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Toss.avg μ (score C η)
     let q3 := Toss.avg μ (dark C)
     let q4 := Toss.avg μ (touch C)
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @Cash.Proof.normAtom ℝ q5 (Toss.avg μ (lengthMove C))
     have q7 := @Cash.Proof.normAtom ℝ q5 (Toss.avg μ (cross C r))
     let q8 := Cash.Proof.pre (Toss.avg μ (cross C r)) 1 Cash.Proof.eps
     have q9 := Cash.Proof.preL (A C) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q7 q10
     let q12 := Cash.Proof.pre (A C) 1 q8
     have q13 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q11 q13) (@Cash.Proof.ajs ℝ _ _ _)
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 hlo
     have q16 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL η _ _ _ 1 q16) rfl
     have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 η) (@Cash.Proof.normAtom ℝ q5 q3) q17
     have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q18 (@Cash.Proof.ajs ℝ _ _ _)
     have q20 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q7 q20) q21
     have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q22 q25) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azl ℝ _ _))
     have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (A C)) q26 q10
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q6 (@Cash.Proof.ajs ℝ _ _ _)) q18 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.normNeg _ _ _ q27 q13) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q29 := @Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Toss.avg μ (lengthMove C)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg μ (lengthMove C)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
       (Toss.avg μ (lengthMove C)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q32 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre η 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q32 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q35 := Cash.Proof.both _ _ _ _ _ _ _ q31 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q36 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q28 q35) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q34 (@Cash.Proof.azr ℝ _ _))
     have q39 := fun (q1 : ¬q2 + η * q3 ≤ q2 + Toss.avg μ (lengthMove C) + η * q3 - A C * (q4 - (q4 - Toss.avg μ (cross C r)))) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q37 q31) :)
     exact Classical.byContradiction q39)


/-- Interior condition. If almost optimal in cold solo,
the stay move has positive weight. -/
lemma interior (μ : Toss C.Move) {η} (hη : 0 < η) (hle : η ≤ C.ε)
    (h : ∀ ν, (C.reservoir K η).solo (cold K) C.P.frozen ν ≤
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η/10) :
    μ .stay ≠ 0 := by
  obtain ⟨ν,hd,hl,hs⟩ := C.surface (K := K) μ η
  have hn : 0 ≤ μ.avg C.dark := μ.ge C.dark_nn
  have h1 : μ.avg C.dark < 1/2 := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      let q2 := Toss.avg μ (dark C)
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q6 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                      have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q6 q7
                                      have q9 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q8) q9
                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q14 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                      have q16 := Cash.Proof.mulL _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj ℝ _ _ _)
                                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      let q19 := Cash.Proof.pre η 1 Cash.Proof.eps
                                      let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q18 (@Cash.Proof.azr ℝ q4 q20)
                                      have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 hη
                                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q19) rfl
                                      have q24 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q19)
                                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q24 rfl
                                      let q26 := Cash.Proof.pre q2 1 q19
                                      have q27 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (Cash.Proof.leaf ⟨2, 0, 0⟩ q26)
                                      have q29 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q19)
                                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                      let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                      have q32 := @Cash.Proof.normMul ℝ _ η q2 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q31 (@Cash.Proof.normAtom ℝ q4 η) (@Cash.Proof.normAtom ℝ q4 q2) q30
                                      let q33 := Game.solo (reservoir C K η) (cold K) (Market.frozen C.P) μ
                                      let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
                                      let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                      have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q33) q32 (@Cash.Proof.aj ℝ q4 q35 q31)
                                      have q37 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q38 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                      let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                      have q41 := @Cash.Proof.both ℝ _ q35 q31 q39 q40 Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      let q42 := Game.solo (reservoir C K η) (cold K) (Market.frozen C.P) ν
                                      let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
                                      let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                      have q45 := @Cash.Proof.aj ℝ q4 q39 (Cash.Proof.node q44 q40)
                                      have q46 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q44 q40) q45
                                      have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q42) (Cash.Proof.normNeg _ _ _ q36 q41) q46
                                      have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 hs
                                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) (@Eq.refl Bool true)
                                      have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) (@Eq.refl Bool true)
                                      have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) (@Eq.refl Bool true)
                                      let q52 := Cash.Proof.leaf ⟨10, 0, 0⟩ q43
                                      let q53 := Cash.Proof.leaf ⟨0, 10, 0⟩ q26
                                      have q54 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ q4 q52 q53)
                                      let q55 := Cash.Proof.leaf ⟨0, 10, 0⟩ q34
                                      have q56 := @Cash.Proof.aj ℝ q4 q55 (Cash.Proof.node q52 q53)
                                      have q57 := Cash.Proof.hmul _ _ _ _ _ q48 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q49 q54 q56)
                                      have q58 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q7
                                      have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q26) rfl
                                      have q63 := @Cash.Proof.aLeaf ℝ q4 q26 (⟨0, 10, 0⟩) (⟨8, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      let q64 := Cash.Proof.leaf ⟨0, 2, 0⟩ q26
                                      have q65 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.aj ℝ q4 q52 q64)
                                      let q66 := Cash.Proof.node q52 q64
                                      have q67 := Cash.Proof.left1 _ _ _ _ _ q65 (@Cash.Proof.aj ℝ q4 q55 q66)
                                      have q69 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                      have q70 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                      have q71 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 10) q70
                                      have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
                                      have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q71 q72
                                      have q74 := @Cash.Proof.aj ℝ q4 q35 (Cash.Proof.leaf ⟨1, 0, 9⟩ q19)
                                      have q75 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q33) (Eq.trans (@Cash.Rules.div_rule ℝ q4 η 10) q73) q74
                                      have q76 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                      have q78 := @Cash.Proof.normNeg ℝ _ q42 q44 q77 (@Cash.Proof.normAtom ℝ q4 q42) q76
                                      have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q35 q77) (Cash.Proof.leaf ⟨1, 0, 9⟩ q19)
                                      have q80 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q35 q77) q79
                                      have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q75 q78 q80) (h ν)
                                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
                                      have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
                                      have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
                                      let q85 := Cash.Proof.leaf ⟨10, 0, 0⟩ q34
                                      let q86 := Cash.Proof.leaf ⟨0, 10, 0⟩ q43
                                      have q87 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ q4 q85 q86)
                                      have q88 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q85 q86) q20
                                      have q89 := Cash.Proof.hmul _ _ _ _ _ q81 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q87 q82 q88)
                                      have q90 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                      have q91 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                      have q92 := @Cash.Proof.left0 ℝ _ q52 q64 q86 Cash.Proof.z q64 q91 (@Cash.Proof.azl ℝ q4 q64)
                                      have q93 := @Cash.Proof.both ℝ _ q55 q66 q85 q86 Cash.Proof.z q64 q64 q90 q92 (@Cash.Proof.azl ℝ q4 q64)
                                      have q94 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q85 q86) q20 (Cash.Proof.node q55 q66) q64 (Cash.Proof.node q64 q20) q93 (@Cash.Proof.aj ℝ q4 q64 q20)
                                      have q97 := fun (q1 : ¬q2 < 1 / 2) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :); have q17 := (Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q4
                                        (⟨2, 0, 0⟩) rfl) q16 :); have q28 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q17 q22 (Cash.Proof.mulL _ _ _ _ _ _ q23 q25 q27) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q58 q12
                                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _)) :); have q60 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q22 q59 q30 :);
                                        have q62 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q31 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q26) q60 (@Cash.Proof.hpos ℝ q4
                                        (⟨8, 0, 0⟩) rfl) q61 :); have q68 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q57 q62 q67 :);
                                        have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q68 q89 q94 :); have q96 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q28 q95
                                        (@Cash.Proof.both ℝ _ _ _ q64 q20 _ _ _ (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q19 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                        (Cash.Proof.hfalse q96 :)
                                      exact Classical.byContradiction q97)
  have h2 : μ.avg C.lit < 1/2 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Toss.avg μ (lit C)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre η 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q6
     let q8 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
     have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C.ε) q7 q9
     have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 hle
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q13 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q12
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q13 q14
     have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q15) q16
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q17 (@Cash.Proof.ajs ℝ _ _ _)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
     have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
     have q26 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q8)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     let q29 := Cash.Proof.pre q2 1 q8
     have q30 := @Cash.Proof.aj ℝ q4 q28 (Cash.Proof.leaf ⟨2, 0, 0⟩ q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q32 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q32 rfl
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
     let q35 := Cash.Proof.pre q2 1 q5
     have q36 := @Cash.Proof.ajs ℝ q4 q34 (Cash.Proof.leaf ⟨0, 2, 0⟩ q35)
     have q37 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q25 q27 q30) (Cash.Proof.mulR _ _ _ _ _ _ q31 q33 q36) (@Cash.Proof.both ℝ _ q28 _ _ q34 _ _ _ (@Cash.Proof.aj ℝ _ q28 _) (@Cash.Proof.ajs ℝ _ _ q34)
       (@Cash.Proof.aj ℝ _ _ _))
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 4⟩) (⟨0, 6, 4⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6, 0, 4⟩) (⟨0, 12, 4⟩) (@Cash.Proof.epsR ℝ q4 q35) (@Eq.refl Bool true)
     let q41 := Cash.Proof.leaf ⟨0, 6, 4⟩ q8
     let q42 := Cash.Proof.leaf ⟨0, 12, 4⟩ q35
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@Cash.Proof.aj ℝ q4 q41 q42)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 4⟩) (⟨6, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨6, 0, 4⟩) (⟨12, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q29) (@Eq.refl Bool true)
     let q46 := Cash.Proof.leaf ⟨6, 0, 4⟩ q5
     let q47 := Cash.Proof.leaf ⟨12, 0, 4⟩ q29
     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ q4 q46 q47)
     let q49 := Cash.Proof.node q41 q42
     have q50 := @Cash.Proof.aj ℝ q4 q49 (Cash.Proof.node q46 q47)
     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q52 (@Cash.Proof.azr ℝ q4 q34)
     have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 hη
     have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q52 (@Cash.Proof.azr ℝ _ _)) hn
     let q56 := Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps
     have q57 := Cash.Proof.preL η _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q56)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
     let q59 := Cash.Proof.pre η 1 q56
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) (@Eq.refl Bool true)
     have q61 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q55 q58) (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q60
     have q62 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q62
     let q64 := Cash.Proof.pre (Toss.avg ν (lit C)) 1 Cash.Proof.eps
     have q65 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Toss.avg ν (lit C))) q63 q65
     have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 hl
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
     have q69 := Cash.Proof.preL C.ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q64)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
     let q71 := Cash.Proof.pre C.ε 1 q64
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
     have q73 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q72
     have q74 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ q34 _ q11 q54 (@Cash.Proof.left1 ℝ _ _ _ q34 _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))) q67
       (Cash.Proof.mulR _ _ _ _ _ _ q68 q70 q73)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 4⟩) (⟨12, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q71) (@Eq.refl Bool true)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 4⟩) (⟨0, 12, 4⟩) (@Cash.Proof.epsR ℝ q4 q29) rfl
     let q77 := Cash.Proof.leaf ⟨12, 0, 4⟩ q71
     let q78 := Cash.Proof.leaf ⟨0, 12, 4⟩ q29
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ q4 q77 q78)
     have q80 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q74 (@Cash.Proof.hpos ℝ q4 (⟨12, 0, 4⟩) rfl) q79
     have q81 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q61 q80 (@Cash.Proof.aj ℝ _ _ _)
     let q82 := Cash.Proof.leaf ⟨10, 0, 0⟩ q59
     have q83 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨12, 0, 4⟩) (⟨0, 12, 4⟩) rfl
     have q84 := @Cash.Proof.right1 ℝ _ q77 q78 q47 Cash.Proof.z q77 q83 (@Cash.Proof.azr ℝ q4 q77)
     let q85 := Cash.Proof.node q46 q77
     have q86 := @Cash.Proof.left1 ℝ _ q46 q47 (Cash.Proof.node q77 q78) q77 q85 q84 (@Cash.Proof.aj ℝ q4 q46 q77)
     let q87 := Cash.Proof.node q49 q82
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q49 q82) q86 (@Cash.Proof.aj ℝ q4 q87 q85)
     let q90 := Game.solo (reservoir C K η) (cold K) (Market.frozen C.P) μ
     have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) q58
     let q92 := Cash.Proof.pre q90 1 Cash.Proof.eps
     let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
     let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
     have q95 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q90) q91 (@Cash.Proof.ajs ℝ q4 q93 q94)
     have q96 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
     let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
     have q100 := @Cash.Proof.both ℝ _ q94 q93 q98 q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q101 := Game.solo (reservoir C K η) (cold K) (Market.frozen C.P) ν
     let q102 := Cash.Proof.pre q101 1 Cash.Proof.eps
     let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q98 q103) q99
     have q105 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q103 q98) q104
     have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q101) (Cash.Proof.normNeg _ _ _ q95 q100) q105
     have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 hs
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q92) (@Eq.refl Bool true)
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q102) (@Eq.refl Bool true)
     let q111 := Cash.Proof.leaf ⟨0, 10, 0⟩ q59
     let q112 := Cash.Proof.leaf ⟨10, 0, 0⟩ q102
     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ q4 q111 q112)
     let q114 := Cash.Proof.leaf ⟨0, 10, 0⟩ q92
     have q115 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q111 q112) q114
     have q116 := Cash.Proof.hmul _ _ _ _ _ q107 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q113 q108 q115)
     have q117 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q119 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 100) q118
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
     have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C.ε) q119 q120
     have q122 := Eq.trans (@Cash.Rules.div_rule ℝ q4 C.ε 100) q121
     have q123 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (baseline C)) q122 (@Cash.Proof.ajs ℝ _ _ _)
     have q124 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q101) (@Cash.Proof.normMul ℝ _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q4 C.ε) (@Cash.Proof.normAtom ℝ q4 (Toss.avg ν (lit C))) q70) (@Cash.Proof.aj ℝ q4 q103 q72)
     have q125 := @Cash.Proof.cLeaf ℝ q4 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
     let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     have q129 := @Cash.Proof.both ℝ _ q103 q72 q127 q128 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q126 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q130 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 99⟩ q8) q127
     let q131 := Cash.Proof.pre (baseline C) 1 Cash.Proof.eps
     have q132 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q131) q128
     have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 99⟩ q8) q127) (Cash.Proof.node q128 (Cash.Proof.leaf ⟨1, 0, 0⟩ q131))
     have q134 := Cash.Proof.normSub _ _ _ _ _ q123 (Cash.Proof.normNeg _ _ _ q124 q129) (Cash.Proof.both _ _ _ _ _ _ _ q130 q132 q133)
     have q135 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q134 (@light_value _ _ _ _ qi2 η _ hd)
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q102) rfl
     let q138 := Cash.Proof.leaf ⟨1, 0, 9⟩ q8
     let q139 := Cash.Proof.leaf ⟨0, 10, 0⟩ q102
     have q140 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ q4 q138 q139)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q131) rfl
     let q143 := Cash.Proof.leaf ⟨0, 10, 0⟩ q71
     let q144 := Cash.Proof.leaf ⟨10, 0, 0⟩ q131
     have q145 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ q4 q143 q144)
     let q146 := Cash.Proof.node q143 q144
     have q147 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q138 q139) q146
     have q148 := Cash.Proof.hmul _ _ _ _ _ q135 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q140 q145 q147)
     have q149 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q151 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 10) q150
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 η) q151 q152
     have q154 := @Cash.Proof.ajs ℝ q4 q93 (Cash.Proof.leaf ⟨1, 0, 9⟩ q5)
     have q155 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q90) (Eq.trans (@Cash.Rules.div_rule ℝ q4 η 10) q153) q154
     let q156 := Game.solo (reservoir C K η) (cold K) (Market.frozen C.P) (Toss.point Move.stay)
     let q157 := Cash.Proof.pre q156 1 Cash.Proof.eps
     have q158 := @Cash.Proof.cLeaf ℝ q4 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q159 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q156) q158
     have q160 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9⟩ q5) q93) (Cash.Proof.leaf ⟨0, 1, 0⟩ q157)
     have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q155 q159 q160) (h (Toss.point Move.stay))
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q157) (@Eq.refl Bool true)
     have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q92) rfl
     let q165 := Cash.Proof.leaf ⟨10, 0, 0⟩ q92
     have q166 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ q4 q34 q165)
     let q167 := Cash.Proof.leaf ⟨0, 10, 0⟩ q157
     have q168 := @Cash.Proof.aj ℝ q4 q167 (Cash.Proof.node q34 q165)
     have q169 := Cash.Proof.hmul _ _ _ _ _ q161 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q162 q166 q168)
     let q170 := Cash.Proof.node q167 q139
     have q171 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q139 q167) (@Cash.Proof.aj ℝ q4 q138 q170)
     let q172 := Cash.Proof.node q143 q165
     have q173 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q143 q165) (@Cash.Proof.aj ℝ q4 q172 q144)
     let q174 := Cash.Proof.node q172 q144
     have q175 := Cash.Proof.right1 _ _ _ _ _ q173 (@Cash.Proof.aj ℝ q4 q34 q174)
     have q176 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q138 q170) (Cash.Proof.node q34 q174)
     have q177 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q148 q169 (Cash.Proof.both _ _ _ _ _ _ _ q171 q175 q176)
     have q178 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have q179 := @Cash.Proof.right1 ℝ _ q143 q165 q114 Cash.Proof.z q143 q178 (@Cash.Proof.azr ℝ q4 q143)
     have q180 := @Cash.Proof.right0 ℝ _ q172 q144 q114 q143 q146 q179 (@Cash.Proof.aj ℝ q4 q143 q144)
     have q181 := @Cash.Proof.right1 ℝ _ q34 q174 q114 q146 (Cash.Proof.node q34 q146) q180 (@Cash.Proof.aj ℝ q4 q34 q146)
     have q182 := @Cash.Proof.cLeaf ℝ q4 q102 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     let q183 := Cash.Proof.node q167 q111
     have q184 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q111 q167) q182 (@Cash.Proof.azr ℝ q4 q183)
     have q185 := Cash.Proof.right1 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q4 q138 q183)
     have q186 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q138 q183) (Cash.Proof.node q34 q146)
     have q187 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q116 q177 (Cash.Proof.both _ _ _ _ _ _ _ q185 q181 q186)
     have q188 := @Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q189 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Toss.avg μ (dark C))) q188
     have q190 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
     have q191 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q15) q189 q190
     have q192 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q191 h1
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨38, 0, 4⟩) (⟨38, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
     have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q32 rfl
     have q201 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨2, 0, 0⟩ q35)
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨6, 0, 4⟩) (⟨12, 0, 4⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
     have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 4⟩) (⟨0, 6, 4⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
     let q205 := Cash.Proof.leaf ⟨12, 0, 4⟩ q35
     have q206 := @Cash.Proof.aj ℝ q4 q205 (Cash.Proof.leaf ⟨0, 6, 4⟩ q5)
     have q208 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
     have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (baseline C)) (Cash.Proof.normNeg _ _ _ q122 q208) (@Cash.Proof.ajs ℝ _ _ _)
     have q210 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
     have q211 := @Cash.Proof.cLeaf ℝ q4 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ q210 q211 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q213 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q156) (Cash.Proof.normNeg _ _ _ q209 q212) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q214 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q213 (@stay_value S _ _ C qi2 η)
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q131) rfl
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q157) rfl
     let q217 := Cash.Proof.leaf ⟨10, 0, 0⟩ q157
     have q218 := Cash.Proof.mulL _ _ _ _ _ _ q136 q216 (@Cash.Proof.aj ℝ q4 q138 q217)
     have q219 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q138 q217) (Cash.Proof.leaf ⟨0, 10, 0⟩ q131)
     have q220 := Cash.Proof.hmul _ _ _ _ _ q214 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q218 q215 q219)
     have q223 := @Cash.Proof.cLeaf ℝ q4 q157 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have q224 := @Cash.Proof.left0 ℝ _ q167 q111 q217 Cash.Proof.z q111 q223 (@Cash.Proof.azl ℝ q4 q111)
     have q225 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (⟨1, 0, 4⟩) rfl
     let q226 := Cash.Proof.leaf ⟨1, 0, 4⟩ q8
     let q227 := Cash.Proof.node q226 q205
     have q228 := @Cash.Proof.right0 ℝ _ q138 q205 q138 q226 q227 q225 (@Cash.Proof.aj ℝ q4 q226 q205)
     have q229 := Cash.Proof.both _ _ _ _ _ _ _ q228 q224 (@Cash.Proof.aj ℝ q4 q227 q111)
     have q230 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 6, 4⟩) (⟨0, 1, 4⟩) rfl
     have q231 := @Cash.Proof.aLeaf ℝ q4 q71 (⟨0, 10, 0⟩) (⟨38, 0, 4⟩) (⟨0, 12, 4⟩) rfl
     have q232 := @Cash.Proof.cLeaf ℝ q4 q131 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     let q233 := Cash.Proof.leaf ⟨0, 12, 4⟩ q71
     have q234 := Cash.Proof.both _ _ _ _ _ _ _ q231 q232 (@Cash.Proof.azr ℝ q4 q233)
     let q235 := Cash.Proof.leaf ⟨0, 1, 4⟩ q5
     have q236 := Cash.Proof.both _ _ _ _ _ _ _ q230 q234 (@Cash.Proof.aj ℝ q4 q235 q233)
     let q237 := Cash.Proof.node q227 q111
     let q238 := Cash.Proof.node q235 q233
     have q239 := Cash.Proof.both _ _ _ _ _ _ _ q229 q236 (@Cash.Proof.aj ℝ q4 q237 q238)
     have q241 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 6, 4⟩) (⟨1, 0, 4⟩) (⟨0, 1, 0⟩) rfl
     have q242 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 12, 4⟩) (⟨12, 0, 4⟩) rfl
     have q243 := @Cash.Proof.both ℝ _ q41 q42 q226 q205 q28 Cash.Proof.z q28 q241 q242 (@Cash.Proof.azr ℝ q4 q28)
     have q244 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
     have q245 := @Cash.Proof.both ℝ _ q49 q82 q227 q111 q28 Cash.Proof.z q28 q243 q244 (@Cash.Proof.azr ℝ q4 q28)
     have q246 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨6, 0, 4⟩) (⟨0, 1, 4⟩) (⟨1, 0, 0⟩) rfl
     have q247 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨12, 0, 4⟩) (⟨0, 12, 4⟩) rfl
     have q248 := @Cash.Proof.both ℝ _ q46 q77 q235 q233 q34 Cash.Proof.z q34 q246 q247 (@Cash.Proof.azr ℝ q4 q34)
     have q249 := @Cash.Proof.both ℝ _ q87 q85 q237 q238 q28 q34 (Cash.Proof.node q28 q34) q245 q248 (@Cash.Proof.aj ℝ q4 q28 q34)
     have q251 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q253 := Cash.Proof.both _ _ _ _ _ _ _ q251 q252 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q255 := fun (q1 : ¬q2 < 1 / 2) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q23 :);
       have q38 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q11 q24 q37 :); have q51 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q38 (@Cash.Proof.hpos ℝ q4 (⟨6, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q48 q50) :);
       have q89 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q51 q81 q88 :); have q193 := (Cash.Proof.hadd _ _ _ _ _ q19 q67 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q62 (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.aj ℝ _ _ _)) :); have q194 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q192 q193 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
       have q195 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q194 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q188 (@Cash.Proof.azl ℝ _ _)) :); have q196 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
       (@Cash.Proof.hadd ℝ _ _ _ _ q34 _ q11 q54 (@Cash.Proof.left1 ℝ _ _ _ q34 _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))) q195 q70 :);
       have q198 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q72 (Cash.Proof.leaf ⟨38, 0, 4⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨38, 0, 4⟩ q71) q196 (@Cash.Proof.hpos ℝ q4 (⟨38, 0, 4⟩) rfl) q197 :);
       have q202 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q54 q24 (Cash.Proof.mulR _ _ _ _ _ _ q199 q200 q201) :); have q207 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q202 (@Cash.Proof.hpos ℝ q4 (⟨6, 0, 4⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q203 q204 q206) :); have q221 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q207 q220 (@Cash.Proof.both ℝ _ q205 _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q138 q217 q205 _ _
       (@Cash.Proof.ajs ℝ _ q205 q138) (@Cash.Proof.aj ℝ _ _ q217)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q222 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q198 q221 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q240 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q187 q222 q239 :);
       have q250 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q89 q240 q249 :); have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q250 q253 :); (Cash.Proof.hfalse q254 :)
     exact Classical.byContradiction q255)
  exact C.stay_live μ (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                           have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                           have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                           have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Toss.avg μ (dark C))) q8
                           have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps))
                           have q11 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q7) q9 q10
                           have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 h1
                           have q13 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q13
                           have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Toss.avg μ (dark C))) (@Cash.Proof.normAtom ℝ q2 (Toss.avg μ (lit C))) (@Cash.Proof.ajs ℝ _ _ _)
                           have q16 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg μ (lit C)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg μ (lit C)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                             (Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps))
                           have q18 := Cash.Proof.normSub _ _ _ _ _ q15 q14 (Cash.Proof.left0 _ _ _ _ _ q16 q17)
                           have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Toss.avg μ (lit C)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Toss.avg μ (lit C))) q20
                           have q22 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Toss.avg μ (lit C)) 1 Cash.Proof.eps))
                           have q23 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q7) q21 q22
                           have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 h2
                           have q25 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                           have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
                           have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg μ (dark C)) 1 Cash.Proof.eps))
                           have q28 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q25 q20 q26) q27
                           have q30 := fun (q1 : ¬Toss.avg μ (dark C) + Toss.avg μ (lit C) < 1) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :);
                             have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.hadd _ _ _ _ _ q19 q24 q28) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                             (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q29 :)
                           exact Classical.byContradiction q30))

end Chart
end OAI.NumberTheory.RankCircuits.PF
