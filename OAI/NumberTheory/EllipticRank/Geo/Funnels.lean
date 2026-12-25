-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Laser

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

inductive Turn | take | keep | emit

def buckets (w : ℕ) := ⌈r.rate * w⌉₊

/-- For each axis, how the two registers exchange bits: into main, to
extra, or neither. Computed from main width; independent of data. -/
def turn (w : ℕ) :=
  if r.buckets w < p.A then Turn.take
  else if r.buckets w > 4*p.A then Turn.emit
  else Turn.keep

def Turn.main (t : Turn) (m : ℕ) :=
  match t with
  | .take => 2*m
  | .keep => m
  | .emit => (m+1)/2

def Turn.extra (t : Turn) (n : ℕ) :=
  match t with
  | .take => (n+1)/2
  | .keep => n
  | .emit => 2*n

/-- Main register size (polynomial state count). -/
def width : ℕ → ℕ
  | 0 => p.A
  | i+1 => (r.turn (width i)).main (r.buckets (width i))

/-- Extra register size (initially for bypass data). -/
def depth : ℕ → ℕ
  | 0 => r.bypass
  | i+1 => (r.turn (r.width i)).extra (depth i)

def mode (i) := r.turn (r.width i)

theorem buckets_range (w : ℕ) :
    r.rate * w ≤ (r.buckets w : ℝ) ∧ (r.buckets w : ℝ) < r.rate*w + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let q3 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                                           let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                                           have q5 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q4
                                           have q6 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q7 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q8 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                           have q9 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl
                                           have q10 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                           have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q10 rfl
                                           have q12 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q13 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                           have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
                                           have q15 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q16 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q12 q12 q13 q13 q14 q15
                                           have q17 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q18 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q16 q7 q8 q9 q11 q17
                                           have q19 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨11, 0, 19⟩) rfl
                                           have q20 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 0⟩) rfl
                                           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q10 rfl
                                           have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q24 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                           have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q23 q24
                                           have q26 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q27 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q6 q18 q19 q20 q21 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q25 q26)
                                           have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                                           have q29 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.azl ℝ q2 q4)
                                           have q31 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast w) 1 RankCircuits.Cash.Proof.eps)
                                           have q32 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 q31
                                           have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                           have q34 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast w)
                                           have q35 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q24
                                           have q36 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast w) 1 RankCircuits.Cash.Proof.eps))
                                           have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 q35 q36
                                           have q38 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 w)
                                           let q39 := RankCircuits.Cash.Proof.pre (rate r) 1 (RankCircuits.Cash.Proof.pre (Nat.cast w) 1 RankCircuits.Cash.Proof.eps)
                                           have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q4 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q34 q33) q41
                                           have q43 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                           have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q42 q43
                                           have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q10 rfl
                                           have q50 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                           have q51 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q19 q49 (RankCircuits.Cash.L.packD _ _ q50)
                                           have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                                           have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q52 q53 q24
                                           have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 10⟩) rfl
                                           have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q56 q24
                                           have q58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                                           have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q61 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 20) q60
                                           have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q10 rfl
                                           have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 11) q61 q62
                                           have q64 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 11 20) q63
                                           have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                                           have q66 := @RankCircuits.Cash.Proof.ajs ℝ q2 q4 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                                           have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q64 q65) q66
                                           have q68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 (And.left (@rate_rule p r))
                                           have q69 := RankCircuits.Cash.L.negD _ _ 5 q57 (RankCircuits.Cash.L.packD _ _ q68)
                                           have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                           have q72 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q3)
                                           have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72
                                           have q74 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q55 q73 q69
                                           have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q10 rfl
                                           have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
                                           have q77 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q4
                                           have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77
                                           have q79 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q19 q78 (RankCircuits.Cash.L.negD _ _ _ q54 q74)
                                           have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q81 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                                           have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q82 q24
                                           have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q25 q24
                                           have q85 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81)) (RankCircuits.Cash.Proof.node
                                             (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                                           have q87 := fun (q1 : ¬0 ≤ rate r * Nat.cast w) => have q45 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                             have q46 := (RankCircuits.Cash.L.negD _ _ 1 q40 (RankCircuits.Cash.L.packD _ _ q45) :); have q48 := (fun (q30 : RankCircuits.Cash.L.D q4 5) =>
                                             RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ 5 2 q30 (RankCircuits.Cash.L.packD _ _ q38) q46 rfl :);
                                             (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q27 q29 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q24) (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ 7 (RankCircuits.Cash.L.refute _ _ q48) q51 q79 (RankCircuits.Cash.L.negD _ _ _ q84 q85) rfl :)
                                           exact Classical.byContradiction q87))⟩

theorem width_range (i) : p.A ≤ r.width i ∧ r.width i ≤ 4*p.A := by
  induction i with
  | zero => rw [width]; omega
  | succ i ih =>
    have l : p.A ≤ 2*r.buckets (r.width i) := by
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := width r i
       let q3 := buckets r q2
       let q4 := 2 * q3
       let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q6 := @RankCircuits.Cash.Rules.castNatMul ℝ q5 4 (Stage.A p)
       have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Stage.A p))
       let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q8) rfl
       have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) q7 q9
       let q11 : ℝ := Nat.cast q2
       let q12 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
       have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q13
       have q15 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
       have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q10) q14 q15
       have q17 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (4 * Stage.A p) (And.right ih)
       have q18 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
       have q19 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨30, 0, 0⟩) rfl
       have q20 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) q20 rfl
       have q22 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q18 q19 q21
       have q23 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
       have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q11 _ _ _ 1 q23) rfl
       have q25 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q24
       have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
       have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
       have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q20 rfl
       have q29 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 20) q28
       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q20 rfl
       have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 11) q29 q30
       have q32 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 11 20) q31
       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q12) rfl
       have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q33
       have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
       have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q35) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q37 := @IsOrderedRing.toMulPosMono _ _ _ Real.instIsOrderedRing
       have q38 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q37 (And.left (@rate_rule p r)) (@Nat.cast_nonneg _ _ _ Real.instIsOrderedRing q2)
       have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q36 q38
       have q40 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨60, 0, 0⟩) rfl
       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 11, 19⟩) (⟨60, 0, 0⟩) (⟨0, 33, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
       let q42 := RankCircuits.Cash.Proof.pre q11 1 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) (@Eq.refl Bool true)
       let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 33, 0⟩ q12
       let q45 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q42
       have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q45)
       have q47 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q46
       have q48 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 q47 (@RankCircuits.Cash.Proof.right0 ℝ _ q44 q45 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q44)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q45))
       have q49 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q3)
       let q50 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
       have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q50) (@Eq.refl Bool true)
       have q52 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q49 q51
       have q53 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 2 q3) q52
       have q54 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q53 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q50 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q57 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
       have q58 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
         (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q50) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q55 q56 q57
       have q59 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q54 q58
       have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q7 q59 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨30, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q50) (@Eq.refl Bool true)
       have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) q20 rfl
       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
       have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       let q66 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q8
       let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q50
       have q68 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ RankCircuits.Cash.Proof.eps) q66) q67
       have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q62 q68
       have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
       have q72 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q44 q71
         (@RankCircuits.Cash.Proof.azl ℝ q5 q44)
       let q73 := RankCircuits.Cash.Proof.node q44 q66
       have q74 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ RankCircuits.Cash.Proof.eps) q66 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨30, 0, 0⟩ RankCircuits.Cash.Proof.eps) q44) q44 q73 q72 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q66)
       have q75 := @RankCircuits.Cash.Proof.aj ℝ q5 q73 (RankCircuits.Cash.Proof.node q45 q67)
       have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.aj ℝ q5 q45 q67) q75
       have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42
       have q80 := @RankCircuits.Cash.Proof.normNeg ℝ _ (rate r * Nat.cast q2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42) q79 q25 q78
       have q81 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q79
       have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q49 q80 q81
       have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 (And.left (@buckets_range p r q2))
       have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) rfl
       have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q50) rfl
       let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q42
       let q87 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q50
       have q88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@RankCircuits.Cash.Proof.aj ℝ q5 q86 q87)
       have q89 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q83 q40 q88
       have q90 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Stage.A p) q2 (And.left ih)
       have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
       have q93 := @RankCircuits.Cash.Proof.aj ℝ q5 q92 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
       have q94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q91) q93
       have q95 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨34, 0, 0⟩) rfl
       have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34, 0, 0⟩) (⟨34, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34, 0, 0⟩) (⟨0, 34, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
       have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q94 q90) q95 q98
       have q100 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q99 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q42 (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) rfl
       have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
       have q103 := @RankCircuits.Cash.Proof.both ℝ _ q45 q67 q86 q87 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q101 q102 q57
       have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q12 (⟨0, 33, 0⟩) (⟨34, 0, 0⟩) (⟨1, 0, 0⟩) rfl
       have q105 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q8 (⟨30, 0, 0⟩) (⟨0, 34, 0⟩) (⟨0, 4, 0⟩) rfl
       have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ _ q92 _)
       have q107 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node q92 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q8))
       have q108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q106 q103 q107
       have q111 := fun (q1 : ¬Stage.A p ≤ q4) => have q61 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (Stage.A p) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q70 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q60 q61) q19 q69 :);
         have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 q70 q76 :);
         have q109 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 q100 q108 :); have q110 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
         (RankCircuits.Cash.Proof.certify _ _ _ _ q16 q17) q109 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q92 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _
         (@Eq.refl Bool true)) q57) :); (RankCircuits.Cash.Proof.hfalse q110 :)
       exact Classical.byContradiction q111)
    have u : r.buckets (r.width i) ≤ 8*p.A := by
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := width r i
       let q3 := buckets r q2
       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q7 rfl
       have q9 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q8
       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 9⟩) (⟨11, 0, 9⟩) q7 rfl
       have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 11) q9 q10
       have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 11 10) q11
       let q13 : ℝ := Nat.cast q2
       let q14 := RankCircuits.Cash.Proof.pre q13 1 RankCircuits.Cash.Proof.eps
       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 9⟩) (⟨1, 0, 0⟩) (⟨11, 0, 9⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q14) rfl
       have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) q15
       have q17 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q13 _ _ _ 1 q17) rfl
       have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) q18
       let q20 := RankCircuits.Cash.Proof.pre q13 1 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q21) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q23 := @IsOrderedRing.toMulPosMono _ _ _ Real.instIsOrderedRing
       have q24 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q23 (And.right (@rate_rule p r)) (@Nat.cast_nonneg _ _ _ Real.instIsOrderedRing q2)
       have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 q24
       have q26 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 4 (Stage.A p)
       have q27 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Stage.A p))
       let q28 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q28) rfl
       have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) q27 q29
       have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) q31
       have q33 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
       have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q26 q30) q32 q33
       have q35 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (4 * Stage.A p) (And.right ih)
       have q36 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨23, 0, 9⟩) rfl
       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨23, 0, 9⟩) (⟨0, 23, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q14) rfl
       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨23, 0, 9⟩) (⟨46, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
       have q39 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q40 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35) q36 q39
       have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q3)
       have q42 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 8 (Stage.A p)
       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q28) rfl
       have q44 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 8) q27 q43
       have q45 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q46 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q42 q44) (@RankCircuits.Cash.Proof.normOne ℝ q4) q45
       have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
       have q49 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
       have q50 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q47 q48 q49
       have q51 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (8 * Stage.A p)) RankCircuits.Cash.Proof.eps) _ _ q46 q50
       have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 q51 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q28 (⟨46, 0, 4⟩) (⟨0, 8, 0⟩) (⟨6, 0, 4⟩) rfl
       let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 23, 9⟩ q14
       have q56 := @RankCircuits.Cash.Proof.ajs ℝ q4 q55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       let q57 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q55
       let q58 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
       let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
       have q60 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q59)
       have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q57 q59) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 4⟩ q28)
       have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q54 q61
       have q64 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Stage.A p) q2 (And.left ih)
       have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q66 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
       have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q13) (RankCircuits.Cash.Proof.normNeg _ _ _ q27 q65) q66
       have q68 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 4⟩) rfl
       have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 4⟩) (⟨6, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q14) rfl
       have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 4⟩) (⟨0, 6, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
       have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q72 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q67 q64) q68 q71
       have q73 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
       have q76 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q3) q59 q75 q41 q74
       have q77 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75
       let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
       have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q75) q78
       have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q73 q76 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q77 q79)
       have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 (And.right (@buckets_range p r q2))
       have q82 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q72 q81 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q78 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q75 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ q75)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q78) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q84 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q14 (⟨0, 23, 9⟩) (⟨6, 0, 4⟩) (⟨0, 11, 9⟩) rfl
       have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@RankCircuits.Cash.Proof.azl ℝ _ _)
       let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 9⟩ q14
       have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q85 q74 (@RankCircuits.Cash.Proof.azr ℝ q4 q86)
       have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q28 (⟨6, 0, 4⟩) (⟨0, 6, 4⟩) rfl
       have q89 := @RankCircuits.Cash.Proof.right1 ℝ _ q78 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 4⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 4⟩ q28) RankCircuits.Cash.Proof.z q78 q88 (@RankCircuits.Cash.Proof.azr ℝ q4 q78)
       have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.aj ℝ q4 q86 q78)
       have q93 := fun (q1 : ¬q3 ≤ 8 * Stage.A p) => have q53 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) (8 * Stage.A p) q3 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
         have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q52 q53) q62 :);
         have q91 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q82 q90 :); have q92 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q25 q91
         (@RankCircuits.Cash.Proof.both ℝ _ _ _ q86 q78 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q20 _ _ rfl) q49) :); (RankCircuits.Cash.Proof.hfalse q92 :)
       exact Classical.byContradiction q93)
    rw [width,turn]
    split_ifs <;> dsimp [Turn.main] <;> omega

theorem width_rule (i) :
    (p.A : ℝ) ≤ (r.width i : ℝ) ∧ (r.width i : ℝ) ≤ 4*p.A :=
  by exact_mod_cast r.width_range i

instance (i) : NeZero (r.width i) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                          have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                          have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                          have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                          have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                          have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                          have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                          have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                          have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                          have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                          have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                          have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                          have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                          have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                          have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                          have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                          have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                          have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                          have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                          have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                          have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                          have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                          have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                          have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                          have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                          have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                          let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                          let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                          have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                          let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                          let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                          have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                          have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                          have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                          have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                          have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                          have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                          have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                          have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                          have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                          have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                          have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                          have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                          have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                          have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                          have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                          have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                          have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                          have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                          have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                          have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                          have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                          have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                          have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                          have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                            ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                          have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                          have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                          have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                          have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                          have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                          have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                          have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                          have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                          have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                          have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                          have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                          have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                          have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                          have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                          have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                          have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                          have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                          have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                          have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                          have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                          have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                          have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                          have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                          have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                          have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                          have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                          have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                          have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                          have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                          have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                          have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                          have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                          let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                          have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                          have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                          have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                          have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                          have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q116 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                          have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                          have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                          have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q92 q93
                                          have q121 := RankCircuits.Cash.L.negD _ _ 4 q120 (RankCircuits.Cash.L.packD _ _ q118)
                                          have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q93
                                          have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                          let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                          have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                          have q128 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
                                          have q130 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q124 q127 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                                            (RankCircuits.Cash.L.negD _ _ 4 q123 q121) q128 (@Eq.refl Bool true)
                                          have q132 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q39 rfl
                                          have q134 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q130) q36 rfl
                                          have q136 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q33 rfl
                                          have q138 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q130) q30 rfl
                                          have q140 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q27 rfl
                                          have q142 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q130) q24 rfl
                                          have q144 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q21 rfl
                                          have q146 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q130) q18 rfl
                                          have q148 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q15 rfl
                                          have q150 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q12 rfl
                                          have q152 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q130) q9 rfl
                                          have q154 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                            RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q6 rfl
                                          let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                          have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                          let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                          let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                          have q161 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                          let q162 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                          have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q165 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                          have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q167 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                          have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q165 q166) (@RankCircuits.Cash.Proof.azl ℝ q2 q167)
                                          have q171 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                          have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                          have q174 := @RankCircuits.Cash.Proof.ajs ℝ q2 q173 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
                                          have q175 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q165 (RankCircuits.Cash.Proof.normNeg _ _ _ q171 q172) q174
                                          have q176 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q175 (And.left (@width_rule p r i))
                                          have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q166 q93
                                          have q179 := RankCircuits.Cash.L.negD _ _ 5 q178 (RankCircuits.Cash.L.packD _ _ q176)
                                          have q180 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q173
                                          have q181 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q167 q173 RankCircuits.Cash.Proof.z q160 q163 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                          let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q173) 1 RankCircuits.Cash.Proof.eps
                                          have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                          let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                          have q186 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q183 (@RankCircuits.Cash.Proof.azl ℝ q2 q185)
                                          have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                                          let q190 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184
                                          have q191 := @RankCircuits.Cash.Proof.both ℝ _ q189 q190 (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ q182) q185 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q187 q188 q93
                                          have q192 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q189 q190)
                                          have q195 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                          have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q171 q195 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                          have q197 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                          have q198 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q196 q197
                                          have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                          have q201 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q200 q114 q38
                                          have q202 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q201 q35
                                          have q203 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q202 q114 q32
                                          have q204 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q203 q29
                                          have q205 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q204 q114 q26
                                          have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q23
                                          have q207 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q206 q114 q20
                                          have q208 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q207 q17
                                          have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q208 q14
                                          have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 q114 q11
                                          have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q8
                                          have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q5
                                          have q213 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q212 (RankCircuits.Cash.Proof.normNeg _ _ _ q171 q172) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)
                                          have q214 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q213 (Stage.cast_A p)
                                          have q215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                          let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps)
                                          have q217 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.azr ℝ q2 q216)
                                          have q218 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q216 q190)
                                          have q222 := fun (q1 : ¬width r i ≠ 0) => have q164 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (width r i) 0
                                            (Classical.byContradiction q1) :); have q169 := (RankCircuits.Cash.Proof.certify _ _ _ _ q168 q164 :); have q170 := (RankCircuits.Cash.L.negD _ _ 4 q163 (RankCircuits.Cash.L.packD _ _ q169) :);
                                            have q194 := (fun (q158 : RankCircuits.Cash.L.D q160 (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q180 q181 q186 _ 4 6 7 q158 q170 q179
                                            (RankCircuits.Cash.L.negD _ _ _ q191 q192) (@Eq.refl Bool true) :); have q199 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.packD _ _ q198) :);
                                            have q220 := (fun (q155 : RankCircuits.Cash.L.D q156 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q161 q215 q217 _ _ 4 _ q155 q199 (RankCircuits.Cash.L.packD _ _ q214) q218
                                            (@Eq.refl Bool true) :); (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154)
                                                                        (RankCircuits.Cash.L.refute _ _ q220) rfl :)
                                          exact Classical.byContradiction q222)⟩

theorem width_succ (i) :
    r.width (i+1) = (r.mode i).main (r.buckets (r.width i)) :=
  by rw [width,mode]

theorem depth_succ (i) : r.depth (i+1) = (r.mode i).extra (r.depth i) :=
  by rw [depth,mode]

theorem buckets_amp (i) :
    (r.buckets (r.width i) : ℝ) + 1 ≤ (r.t/r.u) * r.width i := by
  have := mul_le_mul_of_nonneg_right r.rate_le (Nat.cast_nonneg (r.width i))
  have : 3 ≤ (3/(p.A : ℝ)) * r.width i := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q3 : ℝ := Nat.cast (Stage.A p)
     let q4 : ℝ := Nat.cast (width r i)
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := q3⁻¹
     have q9 := fun (q5 : 0 < q7) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q5
     let q11 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q12
     let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q13 (@RankCircuits.Cash.Proof.azl ℝ q6 q14)
     have q17 := fun (q10 : q3 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q15 q10
     have q18 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q3)
     have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (Stage.A_pos' p)
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := fun (q19 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q14) => have q22 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q19 q20 q21 :); (RankCircuits.Cash.Proof.hfalse q22 :)
     have q24 := Or.resolve_right (Or.imp q9 q17 (And.left (And.right q18))) q23
     have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q3 _ q14 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ q14)) (And.left
       (@width_rule p r i))
     have q26 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q26) rfl
     let q28 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     have q29 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q28)
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
     let q31 := RankCircuits.Cash.Proof.pre q7 1 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
     let q32 := RankCircuits.Cash.Proof.pre q3 1 q28
     have q33 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
     have q34 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q27 q30 q33
     have q35 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24 q25 q34
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q28) rfl
     have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q36
     have q38 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 3 q3) q37
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (RankCircuits.Cash.Proof.preL q7 _ _ _ 1 q26) rfl
     have q40 := @RankCircuits.Cash.Proof.normMul ℝ _ (3 / q3) q4 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q31) q38 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q39
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q31 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q42 := @RankCircuits.Cash.Proof.normNeg ℝ _ (3 / q3 * q4) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q31) q40 q41
     have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 3) q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q45 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 2⟩) rfl
     have q46 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) q46 rfl
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q31) (@Eq.refl Bool true)
     have q49 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
     have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
     have q54 := fun (q52 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q15 q52
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q28)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
     have q59 := @RankCircuits.Cash.Proof.normMul ℝ _ q3 q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3)
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q7) q58
     have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q59 q56) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q62 := fun (q55 : q3 * q7 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q60 q55
     have q63 := Or.imp q54 q62 (And.right (And.right (And.right q18)))
     have q66 := fun (q64 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q14) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q14 _ _ q64 q20 q21)
     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q32) (@Eq.refl Bool true)
     have q69 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
     have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q69
     have q71 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q63 q66) q70
     have q74 := fun (q1 : ¬3 ≤ 3 / q3 * q4) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q51 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q45 q50 :); have q72 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q51 q71 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q73 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 q72 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q73 :)
     exact Classical.byContradiction q74)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : ℝ := Nat.cast (buckets r (width r i))
   let q3 : ℝ := Nat.cast (width r i)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Rules.div_rule ℝ q4 (t r) (u r)
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (u r)⁻¹ 1 RankCircuits.Cash.Proof.eps)
   have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 q6) rfl
   have q8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (t r)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 ((u r)⁻¹)) q7
   have q9 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
   have q10 := RankCircuits.Cash.Proof.preL ((u r)⁻¹) _ _ _ 1 q9
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 q10) (@Eq.refl Bool true)
   have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q5 q8) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q11
   let q13 := RankCircuits.Cash.Proof.pre (t r) 1 (RankCircuits.Cash.Proof.pre (u r)⁻¹ 1 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps))
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q17 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16
   let q18 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q19 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
   have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q14) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q17 q19)
   have q22 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q24 := @RankCircuits.Cash.Rules.div_rule ℝ q4 3 (Nat.cast (Stage.A p))
   have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((Nat.cast (Stage.A p))⁻¹)
   let q26 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p))⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q26) rfl
   have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q25 q27
   have q29 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q26)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q29 rfl
   have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q24 q28) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q30
   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q32
   have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q34 this
   have q36 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 2, 0⟩) rfl
   let q37 := RankCircuits.Cash.Proof.pre q3 1 q26
   let q38 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q37
   have q39 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q38
   have q40 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q22 q35 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q36 q39)
   have q41 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q41) rfl
   let q43 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
   let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q30 (@RankCircuits.Cash.Proof.ajs ℝ q4 q44 q38)
   have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (Eq.trans q24 q28) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q45
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q37 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q50 := @RankCircuits.Cash.Proof.both ℝ _ q38 q44 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q47 q48 q49
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 (RankCircuits.Cash.Proof.normNeg _ _ _ q46 q50) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 qi1
   have q53 := @RankCircuits.Cash.Proof.ajs ℝ q4 q44 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q54 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q3 _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q42)
     (@RankCircuits.Cash.Proof.normOne ℝ q4) q53
   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q57 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q56 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q55
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q44 q56)
   have q59 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q44 q56) q58
   have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 q57 q59
   have q61 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q60 (@And.right _ _ (@buckets_range p r _))
   have q62 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q52 q61 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q56 _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.right0 ℝ _ q44 q56 _ _ q56 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q43 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q56)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q56))
   have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q47 q64
   let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q66
   have q68 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q66) q56
   have q69 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q65 q67) q68
   have q70 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q62 q69
   have q72 := fun (q1 : ¬q2 + 1 ≤ t r / u r * q3) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q71 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 q70 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q56 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q16 _ q66 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q49) q55 q49) :); (RankCircuits.Cash.Proof.hfalse q71 :)
   exact Classical.byContradiction q72)

theorem buckets_le (h : r.rate ≤ 1) (w) : r.buckets w ≤ w :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) h)

theorem no_emit (h : r.rate ≤ 1) (i) : r.mode i ≠ .emit := by
  have := (r.buckets_le h (r.width i)).trans (r.width_range i).2
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

theorem no_take (h : 1 ≤ r.rate) (i) : r.mode i ≠ .take := by
  have : p.A ≤ r.buckets (r.width i) := by
    exact_mod_cast (r.width_rule i).1.trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) h).trans
        (r.buckets_range (r.width i)).1)
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

def capacity (i : ℕ) : ℝ := r.width i * (r.depth i : ℝ)

private theorem half_up (m : ℕ) :
    2*((((m+1)/2 : ℕ)) : ℝ) ≤ m+1 := by
  exact_mod_cast (by omega : 2*((m+1)/2) ≤ m+1)

private theorem capacity_hi (h : 1 ≤ r.rate) (i) :
    r.capacity i ≤ p.A * (r.bypass * (r.t/r.u)^i) := by
  induction i with
  | zero => simp [capacity,depth,width]
  | succ i ih =>
    calc
      _ ≤ ((r.buckets (r.width i) : ℝ) + 1) * r.depth i := by
        rw [capacity,width_succ,depth_succ]
        cases e : r.mode i with
        | take => cases r.no_take h i e
        | keep => dsimp [Turn.main,Turn.extra]; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : ℝ := Nat.cast (buckets r (width r i))
                                                 let q3 : ℝ := Nat.cast (depth r i)
                                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q5 := @RankCircuits.Cash.Rules.natNonneg ℝ q4 (depth r i)
                                                 have q6 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q5
                                                 have q7 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q7) rfl
                                                 have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q8
                                                 have q10 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                 have q12 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q11 q8 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q12
                                                 have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q15 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                 have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q17 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q16 q15
                                                 have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q17) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q16
                                                   (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                 have q21 := fun (q1 : ¬q2 * q3 ≤ (q2 + 1) * q3) => have q19 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q18 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                   have q20 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q6 q19 q14 :); (RankCircuits.Cash.Proof.hfalse q20 :)
                                                 exact Classical.byContradiction q21)
        | emit =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [←mul_assoc,mul_comm _ (2:ℝ)]
          exact mul_le_mul_of_nonneg_right (half_up _) (Nat.cast_nonneg _)
      _ ≤ (r.t/r.u) * r.capacity i := by
        rw [capacity,←mul_assoc]
        gcongr
        exact r.buckets_amp i
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  let q3 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps)
                                                  have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q3
                                                  have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                  let q6 : ℝ := 100 * Nat.cast (Stage.e p).d
                                                  let q7 := q6⁻¹
                                                  have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.e p).d)
                                                  let q9 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps
                                                  have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q9) rfl
                                                  have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 100) q8 q10
                                                  have q12 := RankCircuits.Cash.Proof.invOther _ _ _ _ q11 q11 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7)
                                                  have q13 := RankCircuits.Cash.L.linkGiven _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                  let q16 := RankCircuits.Cash.Proof.pre (u r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                  have q17 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 (u r))
                                                  let q23 := RankCircuits.Cash.Proof.pre (u r) 1 RankCircuits.Cash.Proof.eps
                                                  have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (u r)) q24
                                                  let q26 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                  have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q25 (@RankCircuits.Cash.Proof.azl ℝ q2 q26)
                                                  let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                                  let q32 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                                                  let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                  have q34 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q6)
                                                  have q36 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                  have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q36
                                                  have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q37 (@RankCircuits.Cash.Proof.azr ℝ q2 q33)
                                                  have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q9 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                                  have q44 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q9)
                                                  have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q43) q44
                                                  have q47 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100, 0, 0⟩) rfl
                                                  have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q9) rfl
                                                  have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q50 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e p).d)
                                                  have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q8 q37 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q50
                                                  have q52 := RankCircuits.Cash.L.negD _ _ 5 q49 (RankCircuits.Cash.L.packD _ _ q51)
                                                  have q53 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q47 q48 q52
                                                  have q55 := fun (q42 : q6 < 0) => have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q42 :); have q54 := (RankCircuits.Cash.L.intersect _ 1 _
                                                    (RankCircuits.Cash.L.packD _ _ q46) q53 :); (RankCircuits.Cash.L.botD _ q54 :)
                                                  have q56 := fun (q31 : RankCircuits.Cash.L.D q33 2) => have q41 := (fun (q35 : 0 ≤ q7) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 q35 :);
                                                    have q40 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q39) q31 :); (RankCircuits.Cash.L.botD _ q40 :) :); (Or.elim q34 q41 q55 :)
                                                  have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q32) (@Eq.refl Bool true)
                                                  have q58 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33 q33 (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                                    (@RankCircuits.Cash.Proof.normAtom ℝ q2 q7) q57
                                                  let q59 := 1 / q6
                                                  have q60 := @Eq.trans ℝ q59 (1 * q7) q33 (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q6) q58
                                                  have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                                                  have q63 := @RankCircuits.Cash.Proof.normNeg ℝ _ q59 q33 q62 q60 q61
                                                  have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (u r)) q63 (@RankCircuits.Cash.Proof.aj ℝ q2 q30 q62)
                                                  have q65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 (And.left (@u_rule p r))
                                                  have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q67 := @RankCircuits.Cash.Proof.both ℝ _ q30 q62 q26 q33 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q24 q66 q36
                                                  have q68 := RankCircuits.Cash.L.negD _ _ 5 q67 (RankCircuits.Cash.L.packD _ _ q65)
                                                  have q69 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log (u r))
                                                  have q70 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (u r)) q69
                                                  have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q72 := @RankCircuits.Cash.Proof.left0 ℝ _ q26 q33 q30 RankCircuits.Cash.Proof.z q33 q71 (@RankCircuits.Cash.Proof.azl ℝ q2 q33)
                                                  have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log (u r)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let q74 := RankCircuits.Cash.Proof.pre (Real.log q6⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                  let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                  have q76 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.azr ℝ q2 q75)
                                                  have q77 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log
                                                    (u r)) 1 RankCircuits.Cash.Proof.eps)))
                                                  have q79 := fun (q29 : RankCircuits.Cash.L.D q30 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q70 q72 q76 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q56) q29 q68 q77
                                                    (@Eq.refl Bool true)
                                                  have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q83 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ _ _ q30 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (u r)) (@RankCircuits.Cash.Proof.normAtom ℝ q2
                                                    (u r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q82
                                                  have q84 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                  have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q83 q84
                                                  have q88 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (t r) (u r)
                                                  have q89 := RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q16)
                                                  have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                                                  have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (t r)) (@RankCircuits.Cash.Proof.normAtom ℝ q2 ((u r)⁻¹)) q90
                                                  have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (t r) 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q93 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q88 q91) q92
                                                  have q94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                  have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (t r) 1 q16) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q105 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q25 (@RankCircuits.Cash.Proof.azl ℝ q2 q26)
                                                  have q111 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q36
                                                  have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (u r)) q111 (@RankCircuits.Cash.Proof.azr ℝ q2 q30)
                                                  have q128 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q59 q3 q62 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (t r)) q63
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ q3 q62)) (And.left (@t_rule p r))
                                                  have q129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.azr ℝ q2 q3)
                                                  have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let q131 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q3) 1 RankCircuits.Cash.Proof.eps
                                                  let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                                                  have q133 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q130 (@RankCircuits.Cash.Proof.azl ℝ q2 q132)
                                                  have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  let q136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                                                  have q137 := @RankCircuits.Cash.Proof.both ℝ _ q75 q136 (RankCircuits.Cash.Proof.leaf
                                                    ⟨0, 1, 0⟩ q74) q132 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q134 q135 q36
                                                  have q138 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q75 q136)
                                                  have q140 := fun (q1 : ¬0 ≤ t r / u r) => have q95 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q94 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                    have q97 := (RankCircuits.Cash.L.negD _ _ 1 q96 (RankCircuits.Cash.L.packD _ _ q95) :); have q99 := (fun (q87 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) 4) =>
                                                    RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ 2 (@RankCircuits.Cash.L.topD ℝ q2 q3) q87 q97 (@Eq.refl Bool true) :); have q100 := (RankCircuits.Cash.L.negD _ _ _ q82
                                                    (RankCircuits.Cash.L.refute _ _ q99) :); have q102 := (fun (q81 : (u r)⁻¹ = 0) => have q86 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q85 q81 :);
                                                    have q101 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q86) q100 :); (RankCircuits.Cash.L.botD _ q101 :) :); have q119 := (fun
                                                    (q80 : RankCircuits.Cash.L.D q30 4) => have q107 := (RankCircuits.Cash.L.negD _ _ _ q24 (@RankCircuits.Cash.L.weaken ℝ _ q30 4 5 rfl q80) :); have q109 := (fun
                                                    (q104 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (u r) 0) => have q106 := (RankCircuits.Cash.Proof.certify _ _ _ _ q105 q104 :);
                                                    have q108 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q106) q107 :); (RankCircuits.Cash.L.botD _ q108 :) :); have q115 := (fun
                                                    (q110 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 (u r)) => have q113 := (RankCircuits.Cash.Proof.certify _ _ _ _ q112 q110 :);
                                                    have q114 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q113) (@RankCircuits.Cash.L.weaken ℝ _ q30 4 6 rfl q80) :); (RankCircuits.Cash.L.botD _ q114 :) :);
                                                    have q117 := (fun (q103 : u r ≠ 0) => @Or.elim (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (u r) 0) (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 (u r)) _
                                                    (RankCircuits.Cash.Proof.neCases _ _ _ q103) q109 q115 :); (Or.elim (And.left (RankCircuits.Cash.L.Rules.inv (u r))) q102 q117 :) :); have q120 := (RankCircuits.Cash.L.intersect _ _ _
                                                    (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.refute _ _ q119) :); have q121 := (RankCircuits.Cash.L.negD _ _ _ q24 (@RankCircuits.Cash.L.weaken ℝ _ q30 1 5 rfl q120) :);
                                                    have q123 := (fun (q22 : u r < 0) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q22 :); have q122 := (RankCircuits.Cash.L.intersect _ 1 6
                                                    (RankCircuits.Cash.L.packD _ _ q28) q121 :); (RankCircuits.Cash.L.botD _ q122 :) :); have q124 := (fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) 2) =>
                                                    have q21 := (fun (q18 : 0 ≤ (u r)⁻¹) => have q19 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) q18 :); have q20 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q19) q15 :); (RankCircuits.Cash.L.botD _ q20 :) :);
                                                    (Or.elim q17 q21 q123 :) :); have q125 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q99) :); have q127 := (fun
                                                    (q14 : RankCircuits.Cash.L.D q3 5) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                                    (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ 2 q14 q125 q97 rfl :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 q13 q129 q133 _ _ 5 7 (RankCircuits.Cash.L.refute _ _ q127)
                                                                                                                              (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.packD _ _ q128)
                                                                                                                              (RankCircuits.Cash.L.negD _ _ _ q137 q138) (@Eq.refl Bool true) :)
                                                  exact Classical.byContradiction q140))).trans_eq (by rw [pow_succ]; ring)

set_option maxHeartbeats 4000000 in
theorem capacity_bound (i) :
    r.capacity i ≤ p.A * (r.bypass * (r.t/r.u)^i) + 4*(i:ℝ)*(p.A : ℝ) := by
  rcases le_total 1 r.rate with h|h
  · exact (r.capacity_hi h i).trans (le_add_of_nonneg_right (by positivity))
  induction i with
  | zero => simp [capacity,depth,width]
  | succ i ih =>
    let g := (r.buckets (r.width i) : ℝ) / r.width i
    have e : g * r.capacity i = (r.buckets (r.width i) : ℝ) * r.depth i := by
      unfold g capacity
      rw [←mul_assoc,div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                            have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                            have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                            have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                            have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                            have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                            have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                            have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                            have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                            have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                            have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                            have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                            have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                            have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                            have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                            have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                            have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                            have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                            have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                            have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                            have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                            have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                            have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                            have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                            have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                            have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                            have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                            let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                            let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                            have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                            let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                            let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                            have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                            have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                            have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                            have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                            have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                            have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                            have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                            have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                            have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                            have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                              (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                              (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                            have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                            have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                            have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                            have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                            have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                            have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                            have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                            have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                            have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                            have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                            have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                            have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                            have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                            have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                            have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                              ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                            have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                            have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                            have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                            have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                            have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                            have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                            have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                            have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                            have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                            have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                            have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                            have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                            have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                            have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                            have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                            have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                            have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                            have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                            have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                            have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                            have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                            have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                            have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                            have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                            have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                            have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                            have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                            have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                            have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                            have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                            have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                            have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                            have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                            let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                            have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                            have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                              (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                            have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                            have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                            have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q116 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                            have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                            have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                            have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q92 q93
                                            have q121 := RankCircuits.Cash.L.negD _ _ 4 q120 (RankCircuits.Cash.L.packD _ _ q118)
                                            have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q93
                                            have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                            let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                            have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                            have q128 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
                                            have q130 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q124 q127 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                                              (RankCircuits.Cash.L.negD _ _ 4 q123 q121) q128 (@Eq.refl Bool true)
                                            have q132 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q39 rfl
                                            have q134 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q130) q36 rfl
                                            have q136 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q33 rfl
                                            have q138 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q130) q30 rfl
                                            have q140 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q27 rfl
                                            have q142 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q130) q24 rfl
                                            have q144 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q21 rfl
                                            have q146 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q130) q18 rfl
                                            have q148 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q15 rfl
                                            have q150 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q12 rfl
                                            have q152 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q130) q9 rfl
                                            have q154 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                              RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q6 rfl
                                            let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                            have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                            let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                            let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                            have q161 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                            let q162 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                            have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q164 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                            have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q166 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                            have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q164 q165) (@RankCircuits.Cash.Proof.azl ℝ q2 q166)
                                            have q170 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                            have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                            have q173 := @RankCircuits.Cash.Proof.ajs ℝ q2 q172 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
                                            have q174 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q164 (RankCircuits.Cash.Proof.normNeg _ _ _ q170 q171) q173
                                            have q175 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q174 (And.left (@width_rule p r i))
                                            have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q165 q93
                                            have q178 := RankCircuits.Cash.L.negD _ _ 5 q177 (RankCircuits.Cash.L.packD _ _ q175)
                                            have q179 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q172
                                            have q180 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q166 q172 RankCircuits.Cash.Proof.z q160 q163 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                            let q181 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q172) 1 RankCircuits.Cash.Proof.eps
                                            have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q183 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                            let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q183
                                            have q185 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.azl ℝ q2 q184)
                                            have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
                                            let q189 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q183
                                            have q190 := @RankCircuits.Cash.Proof.both ℝ _ q188 q189 (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1, 0⟩ q181) q184 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q186 q187 q93
                                            have q191 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q188 q189)
                                            have q194 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                            have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q170 q194 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                            have q196 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                            have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q195 q196
                                            have q198 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q197
                                            have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                            have q201 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q200 q114 q38
                                            have q202 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q201 q35
                                            have q203 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q202 q114 q32
                                            have q204 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q203 q29
                                            have q205 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q204 q114 q26
                                            have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q23
                                            have q207 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q206 q114 q20
                                            have q208 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q207 q17
                                            have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q208 q14
                                            have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 q114 q11
                                            have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q8
                                            have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q5
                                            have q213 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q212 (RankCircuits.Cash.Proof.normNeg _ _ _ q170 q171) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)
                                            have q214 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q213 (Stage.cast_A p)
                                            have q215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                            let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps)
                                            have q217 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.azr ℝ q2 q216)
                                            have q218 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q216 q189)
                                            have q222 := fun (q1 : @Not (@Ne ℝ (Nat.cast (width r i)) 0)) => have q168 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q167 (Classical.byContradiction q1) :);
                                              have q169 := (RankCircuits.Cash.L.negD _ _ 4 q163 (RankCircuits.Cash.L.packD _ _ q168) :); have q193 := (fun (q158 : RankCircuits.Cash.L.D q160 (nat_lit 1)) =>
                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q179 q180 q185 _ 4 6 7 q158 q169 q178 (RankCircuits.Cash.L.negD _ _ _ q190 q191) (@Eq.refl Bool true) :);
                                              have q199 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q193) q198 :); have q220 := (fun (q155 : RankCircuits.Cash.L.D q156 3) =>
                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q161 q215 q217 _ _ 4 _ q155 q199 (RankCircuits.Cash.L.packD _ _ q214) q218 (@Eq.refl Bool true) :);
                                              (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q220) rfl :)
                                            exact Classical.byContradiction q222))]
    have gl : g ≤ 1 := (div_le_one (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                        have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                        have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                        have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                        have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                        have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                        have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                        have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                        have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                        have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                        have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                        have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                        have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                        have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                        have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                        have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                        have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                        have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                        have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                        have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                        have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                        let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                        let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                        have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                        let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                        let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                        have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                        have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                        have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                        have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                        have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                        have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                        have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                        have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                        have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                        have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                        have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                        have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                        have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                        have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                        have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                        have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                        have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                        have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                        have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                        have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                        have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                        have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                          ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                        have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                        have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                        have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                        have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                        have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                        have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                        have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                        have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                        have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                        have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                        have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                        have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                        have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                        have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                        have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                        have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                        have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                        have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                        have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                        have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                        have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                        have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                        have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                        have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                        have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                        have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                        have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                        have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                        have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                        have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                        have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                        let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                        have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                        have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                          (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                        have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                        have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                        have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q116 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                        have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                        have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                        have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q92 q93
                                        have q121 := RankCircuits.Cash.L.negD _ _ 4 q120 (RankCircuits.Cash.L.packD _ _ q118)
                                        have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q93
                                        have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                        let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                        have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                        have q128 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
                                        have q130 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q124 q127 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                                          (RankCircuits.Cash.L.negD _ _ 4 q123 q121) q128 (@Eq.refl Bool true)
                                        have q132 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q39 rfl
                                        have q134 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q130) q36 rfl
                                        have q136 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q33 rfl
                                        have q138 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q130) q30 rfl
                                        have q140 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q27 rfl
                                        have q142 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q130) q24 rfl
                                        have q144 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q21 rfl
                                        have q146 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q130) q18 rfl
                                        have q148 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q15 rfl
                                        have q150 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q12 rfl
                                        have q152 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q130) q9 rfl
                                        have q154 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q6 rfl
                                        let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                        have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                        let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                        let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                        have q161 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                        have q162 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                                        have q163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q93) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q162
                                        let q164 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                        have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q166 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                        have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                                        have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q166 q167) (@RankCircuits.Cash.Proof.azl ℝ q2 q168)
                                        have q173 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                        have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                                        have q176 := @RankCircuits.Cash.Proof.ajs ℝ q2 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
                                        have q177 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q166 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) q176
                                        have q178 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q177 (And.left (@width_rule p r i))
                                        have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q167 q93
                                        have q181 := RankCircuits.Cash.L.negD _ _ 5 q180 (RankCircuits.Cash.L.packD _ _ q178)
                                        have q182 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q175
                                        have q183 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q168 q175 RankCircuits.Cash.Proof.z q160 q165 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                        let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                                        have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q186 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                        let q187 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186
                                        have q188 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.azl ℝ q2 q187)
                                        have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                        let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q186
                                        have q193 := @RankCircuits.Cash.Proof.both ℝ _ q191 q192 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184) q187 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q189 q190 q93
                                        have q194 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q191 q192)
                                        have q197 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                        have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q173 q197 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                        have q199 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                        have q200 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q198 q199
                                        have q201 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q200
                                        have q203 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                        have q204 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q203 q114 q38
                                        have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q35
                                        have q206 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q205 q114 q32
                                        have q207 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q206 q29
                                        have q208 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q207 q114 q26
                                        have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q208 q23
                                        have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 q114 q20
                                        have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q17
                                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 q114 q11
                                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q8
                                        have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q5
                                        have q216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q215 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)
                                        have q217 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q216 (Stage.cast_A p)
                                        have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                        let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps)
                                        have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.azr ℝ q2 q219)
                                        have q221 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q219 q192)
                                        have q225 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (width r i)))) => have q170 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q169
                                          (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q171 := (RankCircuits.Cash.L.negD _ _ 5 q165 (RankCircuits.Cash.L.packD _ _ q170) :); have q172 := (RankCircuits.Cash.L.intersect _ 5 6
                                          (RankCircuits.Cash.L.packD _ _ q163) q171 :); have q196 := (fun (q158 : RankCircuits.Cash.L.D q160 (nat_lit 1)) =>
                                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q182 q183 q188 _ _ 6 7 q158 q172 q181 (RankCircuits.Cash.L.negD _ _ _ q193 q194) (@Eq.refl Bool true) :);
                                          have q202 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q196) q201 :); have q223 := (fun (q155 : RankCircuits.Cash.L.D q156 3) =>
                                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q161 q218 q220 _ _ 4 _ q155 q202 (RankCircuits.Cash.L.packD _ _ q217) q221 (@Eq.refl Bool true) :);
                                          (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q223) rfl :)
                                        exact Classical.byContradiction q225))).mpr (by exact_mod_cast r.buckets_le h _)
    have gu : g ≤ r.t/r.u :=
      (div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                        have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                        have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                        have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                        have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                        have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                        have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                        have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                        have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                        have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                        have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                        have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                        have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                        have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                        have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                        have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                        have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                        have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                        have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                        have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                        have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                        let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                        let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                        have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                        let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                        let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                        have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                        have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                        have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                        have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                        have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                          (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                        have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                        have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                        have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                          (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                        have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                        have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                        have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                        have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                        have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                          (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                        have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                        have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                        have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩)
                          (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                        have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                        have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                        have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                        have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
                          (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                        have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                        have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                        have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                          ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                        have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                        have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                        have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                        have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                        have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                        have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                        have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                        have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                        have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                        have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                        have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                        have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                        have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                        have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                        have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                        have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                        have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                        have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                        have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                        have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                        have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                        have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                        have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                        have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                        have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                        have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                        have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                        have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                        have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                        have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                        have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩)
                          (⟨40, 0, 0⟩) rfl
                        let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                        have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                        have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                        have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                        have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                        have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q116 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                        have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                        have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                        have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q92 q93
                        have q121 := RankCircuits.Cash.L.negD _ _ 4 q120 (RankCircuits.Cash.L.packD _ _ q118)
                        have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q93
                        have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                        let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                        have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                        have q128 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
                        have q130 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q124 q127 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                          (RankCircuits.Cash.L.negD _ _ 4 q123 q121) q128 (@Eq.refl Bool true)
                        have q132 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q39 rfl
                        have q134 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q130) q36 rfl
                        have q136 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q33 rfl
                        have q138 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q130) q30 rfl
                        have q140 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q27 rfl
                        have q142 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q130) q24 rfl
                        have q144 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q21 rfl
                        have q146 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q130) q18 rfl
                        have q148 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q15 rfl
                        have q150 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q12 rfl
                        have q152 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q130) q9 rfl
                        have q154 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q6 rfl
                        let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                        have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                        let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                        let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                        have q161 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                        have q162 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                        have q163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                          (@RankCircuits.Cash.Proof.normZero ℝ _) q93) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q162
                        let q164 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                        have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q166 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                        have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                        have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q166 q167) (@RankCircuits.Cash.Proof.azl ℝ q2 q168)
                        have q173 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                        have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                        have q176 := @RankCircuits.Cash.Proof.ajs ℝ q2 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
                        have q177 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q166 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) q176
                        have q178 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q177 (And.left (@width_rule p r i))
                        have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q167 q93
                        have q181 := RankCircuits.Cash.L.negD _ _ 5 q180 (RankCircuits.Cash.L.packD _ _ q178)
                        have q182 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q175
                        have q183 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q168 q175 RankCircuits.Cash.Proof.z q160 q165 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                        let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                        have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q186 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                        let q187 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186
                        have q188 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.azl ℝ q2 q187)
                        have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                        let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q186
                        have q193 := @RankCircuits.Cash.Proof.both ℝ _ q191 q192 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184) q187 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q189 q190 q93
                        have q194 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q191 q192)
                        have q197 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                        have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q173 q197 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                        have q199 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                        have q200 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q198 q199
                        have q201 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q200
                        have q203 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                        have q204 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q203 q114 q38
                        have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q35
                        have q206 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q205 q114 q32
                        have q207 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q206 q29
                        have q208 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q207 q114 q26
                        have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q208 q23
                        have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 q114 q20
                        have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q17
                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 q114 q11
                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q8
                        have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q5
                        have q216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q215 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)
                        have q217 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q216 (Stage.cast_A p)
                        have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                        let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps)
                        have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.azr ℝ q2 q219)
                        have q221 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q219 q192)
                        have q225 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (width r i)))) => have q170 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q169 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                          have q171 := (RankCircuits.Cash.L.negD _ _ 5 q165 (RankCircuits.Cash.L.packD _ _ q170) :); have q172 := (RankCircuits.Cash.L.intersect _ 5 6 (RankCircuits.Cash.L.packD _ _ q163) q171 :); have q196 := (fun
                          (q158 : RankCircuits.Cash.L.D q160 (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q182 q183 q188 _ _ 6 7 q158 q172 q181 (RankCircuits.Cash.L.negD _ _ _ q193 q194) (@Eq.refl Bool true) :);
                          have q202 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q196) q201 :); have q223 := (fun (q155 : RankCircuits.Cash.L.D q156 3) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q161 q218 q220 _ _ 4 _ q155 q202 (RankCircuits.Cash.L.packD _ _ q217) q221 (@Eq.refl Bool true) :);
                          (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q223) rfl :)
                        exact Classical.byContradiction q225))).mpr ((le_add_of_nonneg_right zero_le_one).trans (r.buckets_amp i))
    have gn : 0 ≤ g := by unfold g; positivity
    calc
      _ ≤ (r.buckets (r.width i) : ℝ) * ((r.depth i : ℝ)+1) := by
        rw [capacity,width_succ,depth_succ]
        cases t : r.mode i with
        | emit => cases r.no_emit h i t
        | keep => dsimp [Turn.main,Turn.extra]; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : ℝ := Nat.cast (buckets r (width r i))
                                                 let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q4 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (buckets r (width r i))
                                                 have q5 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
                                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q4
                                                 have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (depth r i))
                                                 have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (depth r i)) 1 RankCircuits.Cash.Proof.eps)
                                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q7) rfl
                                                 have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q6 q8
                                                 have q10 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q11 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                 have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                 have q13 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                   (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre (Nat.cast (depth r i)) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q14 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q12 q8 q13
                                                 have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q10 q14
                                                 have q16 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                 have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre (Nat.cast (depth r i)) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                                   (⟨0, 1, 0⟩) rfl
                                                 have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q17 q18 q16
                                                 have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q19) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q17
                                                   (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                 have q23 := fun (q1 : ¬q2 * Nat.cast (depth r i) ≤ q2 * (Nat.cast (depth r i) + 1)) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20
                                                   (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q22 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q5 q21 q18 :); (RankCircuits.Cash.Proof.hfalse q22 :)
                                                 exact Classical.byContradiction q23)
        | take =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [mul_comm (2:ℝ),mul_assoc]
          exact mul_le_mul_of_nonneg_left (half_up _) (Nat.cast_nonneg _)
      _ ≤ g * r.capacity i + 4*p.A := by
        rw [e,mul_add,mul_one]
        exact add_le_add le_rfl (by exact_mod_cast (r.buckets_le h _).trans (r.width_range i).2)
      _ ≤ _ := by
        apply (add_le_add (mul_le_mul_of_nonneg_left ih gn) le_rfl).trans
        rw [mul_add]
        apply (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right gu (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : ℝ := Nat.cast (bypass r)
                                                          let q3 := t r / u r
                                                          let q4 := q3 ^ i
                                                          let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps)
                                                          have q7 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q6
                                                          have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                          let q9 : ℝ := 100 * Nat.cast (Stage.e p).d
                                                          let q10 := q9⁻¹
                                                          have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Stage.e p).d)
                                                          let q12 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 RankCircuits.Cash.Proof.eps
                                                          have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q12) rfl
                                                          have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 100) q11 q13
                                                          have q15 := RankCircuits.Cash.Proof.invOther _ _ _ _ q14 q14 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q10)
                                                          have q16 := RankCircuits.Cash.L.linkGiven _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                          let q19 := RankCircuits.Cash.Proof.pre (u r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                          have q20 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 (u r))
                                                          let q26 := RankCircuits.Cash.Proof.pre (u r) 1 RankCircuits.Cash.Proof.eps
                                                          have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q27
                                                          have q29 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                                          have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q28 q29
                                                          let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                          let q35 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
                                                          let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                                          have q37 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q9)
                                                          have q39 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                          have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q39
                                                          have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q10) q40 (@RankCircuits.Cash.Proof.azr ℝ q5 q36)
                                                          have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                                          have q47 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q12)
                                                          have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q46) q47
                                                          have q50 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100, 0, 0⟩) rfl
                                                          have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                                          have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q53 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 ((Stage.e p).d)
                                                          have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q11 q40 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q53
                                                          have q55 := RankCircuits.Cash.L.negD _ _ 5 q52 (RankCircuits.Cash.L.packD _ _ q54)
                                                          have q56 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q50 q51 q55
                                                          have q58 := fun (q45 : q9 < 0) => have q49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q45 :); have q57 := (RankCircuits.Cash.L.intersect _ 1 _
                                                            (RankCircuits.Cash.L.packD _ _ q49) q56 :); (RankCircuits.Cash.L.botD _ q57 :)
                                                          have q59 := fun (q34 : RankCircuits.Cash.L.D q36 2) => have q44 := (fun (q38 : 0 ≤ q10) =>
                                                            have q42 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 q38 :); have q43 := (RankCircuits.Cash.L.intersect _ 5 _
                                                            (RankCircuits.Cash.L.packD _ _ q42) q34 :); (RankCircuits.Cash.L.botD _ q43 :) :); (Or.elim q37 q44 q58 :)
                                                          have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q35) (@Eq.refl Bool true)
                                                          have q61 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36 q36 (@RankCircuits.Cash.Proof.normOne ℝ q5)
                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q5 q10) q60
                                                          have q62 := @Eq.trans ℝ (1 / q9) (1 * q10) q36 (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q9) q61
                                                          have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q64 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q9) q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q62 q63
                                                          have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q64 (@RankCircuits.Cash.Proof.ajs ℝ _ q33 _)
                                                          have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 (And.left (@u_rule p r))
                                                          have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q68 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q33 q36 (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 1, 0⟩ q26) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q67 q27 q39
                                                          have q69 := RankCircuits.Cash.L.negD _ _ 5 q68 (RankCircuits.Cash.L.packD _ _ q66)
                                                          have q70 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log (u r))
                                                          have q71 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q70
                                                          have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q73 := @RankCircuits.Cash.Proof.left1 ℝ _ q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q33 RankCircuits.Cash.Proof.z q36 q72 (@RankCircuits.Cash.Proof.azr ℝ q5 q36)
                                                          have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Real.log (u r)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q75 := RankCircuits.Cash.Proof.pre (Real.log q9⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                          let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                                                          have q77 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.azr ℝ q5 q76)
                                                          have q78 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q76 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log
                                                            (u r)) 1 RankCircuits.Cash.Proof.eps)))
                                                          have q80 := fun (q32 : RankCircuits.Cash.L.D q33 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q71 q73 q77 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q59) q32 q69 q78
                                                            (@Eq.refl Bool true)
                                                          have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q84 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ _ _ q33 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r))
                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q83
                                                          have q85 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                                                          have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q84 q85
                                                          have q90 := And.left (@RankCircuits.Cash.Rules.powFacts ℝ q5 q3 i)
                                                          let q94 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                          let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                                          let q98 := RankCircuits.Cash.Proof.pre q2 1 q94
                                                          let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                                          have q101 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Stage.A p))
                                                          have q102 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q94)
                                                          have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                          have q104 := @RankCircuits.Cash.Proof.normMul ℝ _ q2 q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q95 q99
                                                            (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q103
                                                          have q105 := @RankCircuits.Cash.Proof.preL ℝ _ (Nat.cast (Stage.A p)) RankCircuits.Cash.Proof.eps q98 q98 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q98)
                                                          have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
                                                          have q107 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q101 q104 q106
                                                          let q108 := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 q98
                                                          have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q107 q109) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                          have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q116 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (Stage.A p)
                                                          have q117 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q101 q40 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q116
                                                          have q123 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (bypass r)
                                                          have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q40
                                                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q123
                                                          have q131 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (t r) (u r)
                                                          have q132 := RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19)
                                                          have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                                                          have q134 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (t r)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 ((u r)⁻¹)) q133
                                                          have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (t r) 1 q19) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q136 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q131 q134) q135
                                                          have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q136 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                          have q149 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q28 q29
                                                          have q155 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q39
                                                          have q156 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q155 (@RankCircuits.Cash.Proof.azr ℝ q5 q33)
                                                          have q172 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (t r)) q64
                                                            (@RankCircuits.Cash.Proof.ajs ℝ _ q6 _)) (And.left (@t_rule p r))
                                                          have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q67 q173 q39
                                                          have q175 := RankCircuits.Cash.L.negD _ _ 5 q174 (RankCircuits.Cash.L.packD _ _ q172)
                                                          have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q176 q39
                                                          have q178 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.azl ℝ q5 q6)
                                                          have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps)
                                                          have q181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azr ℝ q5 q180)
                                                          have q182 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q180 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75))
                                                          have q184 := fun (q1 : ¬0 ≤ Nat.cast (Stage.A p) * (q2 * q4)) => have q111 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q110
                                                            (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q113 := (RankCircuits.Cash.L.negD _ _ 1 q112 (RankCircuits.Cash.L.packD _ _ q111) :); have q115 := (fun
                                                            (q100 : RankCircuits.Cash.L.D (K := ℝ) (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p))
                                                            (nat_lit 1) RankCircuits.Cash.Proof.eps)) (nat_lit 4)) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ 2 q100 (@RankCircuits.Cash.L.topD ℝ q5 q99) q113
                                                            (@Eq.refl Bool true) :); have q118 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q115) (RankCircuits.Cash.L.packD _ _ q117) :); have q120 := (fun
                                                            (q97 : RankCircuits.Cash.L.D q99 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ 2 q118 q97 q113 (@Eq.refl Bool true) :); have q122 := (fun (q96 : RankCircuits.Cash.L.D
                                                            (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : RankCircuits.Cash.Proof.Q } (RankCircuits.Cash.Proof.pre q2
                                                            (nat_lit 1) RankCircuits.Cash.Proof.eps)) (nat_lit 4)) => RankCircuits.Cash.L.Product.conflict _ _ _ q103 _ _ _ q96 (@RankCircuits.Cash.L.topD ℝ q5 q95)
                                                            (RankCircuits.Cash.L.refute _ _ q120) (@Eq.refl Bool true) :); have q125 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q122)
                                                            (RankCircuits.Cash.L.packD _ _ q124) :); have q127 := (fun (q93 : RankCircuits.Cash.L.D q95 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q103 _ _ _ q125 q93
                                                            (RankCircuits.Cash.L.refute _ _ q120) (@Eq.refl Bool true) :); have q129 := (fun (q91 : 0 ≤ q3 ^ i) =>
                                                            have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) q40
                                                            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q91 :); have q128 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q92) (RankCircuits.Cash.L.refute _ _ q127) :);
                                                            (RankCircuits.Cash.L.botD _ q128 :) :); have q141 := (fun (q89 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 q19)) 5) =>
                                                            have q140 := (fun (q130 : q3 < 0) => have q138 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q137 q130 :);
                                                            have q139 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q138) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q135 q89) :); (RankCircuits.Cash.L.botD _ q139 :) :);
                                                            (Or.elim q90 q129 q140 :) :); have q143 := (fun (q88 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) 4) =>
                                                            RankCircuits.Cash.L.Product.conflict _ _ _ q133 _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q6) q88 (RankCircuits.Cash.L.refute _ _ q141) (@Eq.refl Bool true) :);
                                                            have q144 := (RankCircuits.Cash.L.negD _ _ _ q83 (RankCircuits.Cash.L.refute _ _ q143) :); have q146 := (fun (q82 : (u r)⁻¹ = 0) =>
                                                            have q87 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q86 q82 :); have q145 := (RankCircuits.Cash.L.intersect _ 4 3
                                                            (RankCircuits.Cash.L.packD _ _ q87) q144 :); (RankCircuits.Cash.L.botD _ q145 :) :); have q163 := (fun (q81 : RankCircuits.Cash.L.D q33 4) =>
                                                            have q151 := (RankCircuits.Cash.L.negD _ _ _ q27 (@RankCircuits.Cash.L.weaken ℝ _ q33 4 5 rfl q81) :); have q153 := (fun
                                                            (q148 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (u r) 0) => have q150 := (RankCircuits.Cash.Proof.certify _ _ _ _ q149 q148 :);
                                                            have q152 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q150) q151 :); (RankCircuits.Cash.L.botD _ q152 :) :); have q159 := (fun
                                                            (q154 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 (u r)) => have q157 := (RankCircuits.Cash.Proof.certify _ _ _ _ q156 q154 :);
                                                            have q158 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q157) (@RankCircuits.Cash.L.weaken ℝ _ q33 4 6 rfl q81) :); (RankCircuits.Cash.L.botD _ q158 :) :);
                                                            have q161 := (fun (q147 : u r ≠ 0) => @Or.elim (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (u r) 0) (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0
                                                            (u r)) _ (RankCircuits.Cash.Proof.neCases _ _ _ q147) q153 q159 :); (Or.elim (And.left (RankCircuits.Cash.L.Rules.inv (u r))) q146 q161 :) :);
                                                            have q164 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q163) :); have q165 := (RankCircuits.Cash.L.negD _ _ _ q27
                                                            (@RankCircuits.Cash.L.weaken ℝ _ q33 1 5 rfl q164) :); have q167 := (fun (q25 : u r < 0) =>
                                                            have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q25 :); have q166 := (RankCircuits.Cash.L.intersect _ 1 6
                                                            (RankCircuits.Cash.L.packD _ _ q31) q165 :); (RankCircuits.Cash.L.botD _ q166 :) :); have q168 := (fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf
                                                            ⟨1, 0, 0⟩ q19) 2) => have q24 := (fun (q21 : 0 ≤ (u r)⁻¹) => have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _
                                                            (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                            (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q21 :); have q23 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q22) q18 :);
                                                            (RankCircuits.Cash.L.botD _ q23 :) :); (Or.elim q20 q24 q167 :) :); have q169 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q168)
                                                            (RankCircuits.Cash.L.refute _ _ q143) :); have q171 := (fun (q17 : RankCircuits.Cash.L.D q6 5) => RankCircuits.Cash.L.Product.conflict _ _ _
                                                            (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q17 q169
                                                            (RankCircuits.Cash.L.refute _ _ q141) rfl :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q7 q16 q178 q181 _ _ 5 _ (RankCircuits.Cash.L.refute _ _ q171)
                                                                                                             (RankCircuits.Cash.L.refute _ _ q59) (RankCircuits.Cash.L.negD _ _ 6 q177 q175) q182 (@Eq.refl Bool true) :)
                                                          exact Classical.byContradiction q184)))
            (mul_le_of_le_one_left (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                        let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast i)
                                        have q5 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                        have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5
                                        have q7 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))
                                        have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q6 q7
                                        have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 i)
                                        have q10 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (Stage.A p)
                                        have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q6
                                          (@RankCircuits.Cash.Proof.azr ℝ _ _)) q10
                                        have q12 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl
                                        have q13 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q13 rfl
                                        have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 4) q4 q14
                                        have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Stage.A p))
                                        have q17 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps)
                                        have q18 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 q17
                                        have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
                                        have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q15 q16 q19
                                        have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps)) (⟨4, 0, 0⟩)
                                          (⟨0, 4, 0⟩) rfl
                                        have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q21) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                        have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps)) (⟨0, 4, 0⟩)
                                          (⟨4, 0, 0⟩) rfl
                                        have q26 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps))
                                        have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
                                        have q30 := fun (q1 : @Not (@LE.le ℝ _ 0 (4 * Nat.cast i * Nat.cast (Stage.A p)))) => have q23 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22
                                          (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q25 := (RankCircuits.Cash.L.negD _ _ 1 q24 (RankCircuits.Cash.L.packD _ _ q23) :);
                                          have q28 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q12 q27 q25 :);
                                          (RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) 5 5 _
                                             (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.packD _ _ q11) q28 rfl :)
                                        exact Classical.byContradiction q30)) gl)) le_rfl).trans_eq
        rw [pow_succ,Nat.cast_succ]
        ring

set_option maxHeartbeats 4000000 in
/-- Final capacity (hence maximum load per y tile in assignment before
phases) has plenty of slack relative to palette size. -/
theorem load_bound : r.capacity p.e.d ≤ p.e.s^80000 * r.I := by
  have h := (mul_le_mul_of_nonneg_right r.bypass_rule' (by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := t r / u r
                                                            let q3 := (Stage.e p).d
                                                            let q4 := q2 ^ q3
                                                            let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                            let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps)
                                                            have q7 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q6
                                                            have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                            let q9 : ℝ := Nat.cast q3
                                                            let q10 := 100 * q9
                                                            let q11 := q10⁻¹
                                                            let q12 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
                                                            have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q12) rfl
                                                            have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 100) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9) q13
                                                            have q15 := RankCircuits.Cash.Proof.invOther _ _ _ _ q14 q14 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11)
                                                            have q16 := RankCircuits.Cash.L.linkGiven _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                            let q19 := RankCircuits.Cash.Proof.pre (u r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                            have q20 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 (u r))
                                                            let q26 := RankCircuits.Cash.Proof.pre (u r) 1 RankCircuits.Cash.Proof.eps
                                                            have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q27
                                                            have q29 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
                                                            have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q28 q29
                                                            let q34 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
                                                            let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                                            have q36 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q10)
                                                            have q38 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                            have q39 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q38
                                                            have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q39 (@RankCircuits.Cash.Proof.azr ℝ q5 q35)
                                                            have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                                            have q46 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q12)
                                                            have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q45) q46
                                                            have q49 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100, 0, 0⟩) rfl
                                                            have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                                            have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            let q54 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                            have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q55
                                                            let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                                            have q58 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q57
                                                            have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q56 q58
                                                            let q62 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q57
                                                            have q63 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                                            have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q56 (@RankCircuits.Cash.Proof.azl ℝ q5 q57)
                                                            have q69 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                                            have q70 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                            have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q72 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                                                            let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps)
                                                            have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q74 q64 q38
                                                            have q94 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9) q39
                                                              (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q5 q3)
                                                            have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q34) (@Eq.refl Bool true)
                                                            have q101 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q35 q35 (@RankCircuits.Cash.Proof.normOne ℝ q5)
                                                              (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q100
                                                            have q102 := @Eq.trans ℝ (1 / q10) (1 * q11) q35 (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q10) q101
                                                            have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q104 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q10) q35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q102 q103
                                                            have q105 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q104 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                            have q106 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q105 (And.left (@u_rule p r))
                                                            have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q108 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (RankCircuits.Cash.Proof.leaf
                                                              ⟨0, 1, 0⟩ q26) q35 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q27 q107 q38
                                                            have q109 := RankCircuits.Cash.L.negD _ _ 5 q108 (RankCircuits.Cash.L.packD _ _ q106)
                                                            have q110 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log (u r))
                                                            have q111 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (u r)) q110
                                                            have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q113 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) RankCircuits.Cash.Proof.z q35 q112
                                                              (@RankCircuits.Cash.Proof.azl ℝ q5 q35)
                                                            let q114 := RankCircuits.Cash.Proof.pre (Real.log (u r)) 1 RankCircuits.Cash.Proof.eps
                                                            have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            let q116 := RankCircuits.Cash.Proof.pre (Real.log q10⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                            have q117 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
                                                            have q118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q117
                                                            have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
                                                            have q122 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114) q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (RankCircuits.Cash.Proof.leaf
                                                              ⟨1, 0, 0⟩ q116) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q119 q120 q38
                                                            have q123 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114) q121)
                                                            have q132 := And.left (@RankCircuits.Cash.Rules.powFacts ℝ q5 q2 q3)
                                                            have q138 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (t r) (u r)
                                                            have q139 := RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q19)
                                                            have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                                                            have q141 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (t r)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 ((u r)⁻¹)) q140
                                                            have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (t r) 1 q19) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q143 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q138 q141) q142
                                                            have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q143 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                            have q154 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5
                                                              (t r)) q104 (@RankCircuits.Cash.Proof.aj ℝ _ q6 _)) (And.left (@t_rule p r))
                                                            have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.azr ℝ q5 q6)
                                                            let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps)
                                                            have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.azr ℝ q5 q156)
                                                            have q158 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q156 q121)
                                                            have q160 := fun (q1 : ¬0 ≤ q4) => have q66 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                              have q67 := (@RankCircuits.Cash.L.packD ℝ _ q57 RankCircuits.Cash.Proof.Kind.gt q66 :); have q68 := (@RankCircuits.Cash.L.negD ℝ _ q57 (RankCircuits.Cash.Proof.leaf
                                                              ⟨1, 0, 0⟩ q54) 1 q64 q67 :); have q77 := (fun (q61 : RankCircuits.Cash.L.D q62 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q63
                                                              (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q71 q72) (@RankCircuits.Cash.Proof.azr ℝ q5 q73) 2 1 5 _ q68 (RankCircuits.Cash.L.packD _ _ q69) (RankCircuits.Cash.L.negD _ _ _ q75 q61)
                                                              (@RankCircuits.Cash.L.topD ℝ q5 q73) (@Eq.refl Bool true) :); have q78 := (@RankCircuits.Cash.L.weaken ℝ _ q62 1 3 rfl (RankCircuits.Cash.L.refute _ _ q77) :); have q80 := (fun
                                                              (q53 : q4 = 1) => have q60 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q59 q53 :); have q79 := (RankCircuits.Cash.L.intersect _ 4 _
                                                              (RankCircuits.Cash.L.packD _ _ q60) q78 :); (RankCircuits.Cash.L.botD _ q79 :) :); have q93 := (fun (q52 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf
                                                              ⟨1, 0, 0⟩ q12) 4) => have q85 := (fun (q82 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q9 0) => have q83 := (RankCircuits.Cash.L.packD _ _
                                                              (@RankCircuits.Cash.Proof.certify ℝ _ _ q9 _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q9 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5)
                                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ q9 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9) q51) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q82) :);
                                                              have q84 := (RankCircuits.Cash.L.intersect _ 1 6 q83 (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q51 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) q52)) :);
                                                              (RankCircuits.Cash.L.botD _ q84 :) :); have q89 := (fun (q86 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q9) => have q87 := (RankCircuits.Cash.L.packD _ _
                                                              (@RankCircuits.Cash.Proof.certify ℝ _ _ _ q9 _ (@RankCircuits.Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9)
                                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q38) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q86) :);
                                                              have q88 := (RankCircuits.Cash.L.intersect _ 1 _ q87 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 6 (@Eq.refl Bool true) q52) :); (RankCircuits.Cash.L.botD _ q88 :) :); have q91 := (fun
                                                              (q81 : q9 ≠ 0) => @Or.elim (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q9 0) (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q9) _
                                                              (RankCircuits.Cash.Proof.neCases _ _ _ q81) q85 q89 :); (Or.elim (And.left (RankCircuits.Cash.L.Rules.npow q2 q3)) q80 q91 :) :); have q95 := (RankCircuits.Cash.L.intersect _ _ 5
                                                              (RankCircuits.Cash.L.refute _ _ q93) (RankCircuits.Cash.L.packD _ _ q94) :); have q96 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q49 q50
                                                              (RankCircuits.Cash.L.negD _ _ _ q51 q95) :); have q98 := (fun (q44 : q10 ≤ 0) => have q48 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 q44 :);
                                                              have q97 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q48) q96 :); (RankCircuits.Cash.L.botD _ q97 :) :); have q99 := (fun
                                                              (q33 : RankCircuits.Cash.L.D q35 6) => have q43 := (fun (q37 : 0 < q11) => have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q37 :);
                                                              have q42 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q41) q33 :); (RankCircuits.Cash.L.botD _ q42 :) :); (Or.elim (And.left
                                                              (And.right q36)) q43 q98 :) :); have q125 := (fun (q32 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) 6) =>
                                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q111 q113 q118 _ _ 6 7 (RankCircuits.Cash.L.refute _ _ q99) q32 q109 (RankCircuits.Cash.L.negD _ _ _ q122 q123)
                                                              (@Eq.refl Bool true) :); have q126 := (@RankCircuits.Cash.L.weaken ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) 1 5 rfl (RankCircuits.Cash.L.refute _ _ q125) :);
                                                              have q128 := (fun (q25 : u r < 0) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q25 :);
                                                              have q127 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q31) (RankCircuits.Cash.L.negD _ _ _ q27 q126) :); (RankCircuits.Cash.L.botD _ q127 :) :);
                                                              have q129 := (fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) 2) => have q24 := (fun (q21 : 0 ≤ (u r)⁻¹) =>
                                                              have q22 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q21 :);
                                                              have q23 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q22) q18 :); (RankCircuits.Cash.L.botD _ q23 :) :); (Or.elim q20 q24 q128 :) :); have q136 := (fun
                                                              (q133 : 0 ≤ q2 ^ q3) => have q134 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _
                                                              (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q39 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q133 :); have q135 := (RankCircuits.Cash.L.intersect _ 5 2
                                                              (RankCircuits.Cash.L.packD _ _ q134) q68 :); (RankCircuits.Cash.L.botD _ q135 :) :); have q148 := (fun (q131 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                              (RankCircuits.Cash.Proof.pre (t r) 1 q19)) 5) => have q147 := (fun (q137 : q2 < 0) =>
                                                              have q145 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 q137 :); have q146 := (RankCircuits.Cash.L.intersect _ 1 6
                                                              (RankCircuits.Cash.L.packD _ _ q145) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q142 q131) :); (RankCircuits.Cash.L.botD _ q146 :) :); (Or.elim q132 q136 q147 :) :); have q150 := (fun
                                                              (q130 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q140 _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q6) q130
                                                              (RankCircuits.Cash.L.refute _ _ q148) (@Eq.refl Bool true) :); have q151 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q129)
                                                              (RankCircuits.Cash.L.refute _ _ q150) :); have q153 := (fun (q17 : RankCircuits.Cash.L.D q6 5) => RankCircuits.Cash.L.Product.conflict _ _ _
                                                              (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q17 q151
                                                              (RankCircuits.Cash.L.refute _ _ q148) rfl :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q7 q16 q155 q157 _ _ 5 _ (RankCircuits.Cash.L.refute _ _ q153)
                                                                                                               (RankCircuits.Cash.L.refute _ _ q99) (RankCircuits.Cash.L.packD _ _ q154) q158 (@Eq.refl Bool true) :)
                                                            exact Classical.byContradiction q160))).trans r.reserve
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (Stage.e p).d
   let q3 := (Stage.e p).s
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (I r)) 1 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 90000 q6)
   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 : ℝ := Nat.cast (bypass r)
   let q11 := (t r / u r) ^ q2
   let q12 := RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps
   let q13 := RankCircuits.Cash.Proof.pre q10 1 q12
   let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q14) 1 RankCircuits.Cash.Proof.eps
   let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q17 := RankCircuits.Cash.Proof.node q9 q16
   have q18 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
   have q19 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q14
   let q21 : ℝ := Nat.cast (Stage.A p)
   let q22 := RankCircuits.Cash.Proof.pre q21 1 RankCircuits.Cash.Proof.eps
   have q23 := RankCircuits.Cash.Proof.preR q11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q22)
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q10 _ _ _ 1 q23) (@Eq.refl Bool true)
   let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
   have q28 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q27
   have q29 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q26
   have q31 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q32 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q31
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)
   have q36 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q31
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q31
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)
   have q44 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q31
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)
   have q48 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q31
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)
   have q52 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q31
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)
   have q56 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q31
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)
   have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q31
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)
   have q64 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q31
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)
   have q68 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q31
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)
   have q72 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q31
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)
   have q76 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q31
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)
   have q80 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q31
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
   have q84 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q83
   let q86 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
   let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   have q88 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q87
   have q89 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q90 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl
   have q91 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q31 rfl
   have q93 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨5, 0, 0⟩) rfl
   have q94 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q31 rfl
   have q96 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
     (⟨4, 0, 0⟩) rfl
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q31 rfl
   have q98 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q99 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q89 q89 q91 q91 q97 q98
   have q100 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q99 q99 q94 q94 q95 q96
   have q101 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q100 q89 q90 q91 q92 q93
   have q102 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q31 rfl
   have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
     (⟨10, 0, 0⟩) rfl
   have q105 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q101 q101 q102 q102 q103 q104
   have q106 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1024, 0, 0⟩) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q31 rfl
   have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
     (⟨20, 0, 0⟩) rfl
   have q109 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q105 q105 q106 q106 q107 q108
   have q110 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1048576, 0, 0⟩) rfl
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q31 rfl
   have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
     (⟨40, 0, 0⟩) rfl
   have q113 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q109 q109 q110 q110 q111 q112
   have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
   have q115 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q87 (RankCircuits.Cash.Proof.leaf
     ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q87 q114 (@RankCircuits.Cash.Proof.azl ℝ q5 q87)
   have q116 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1099511627776, 0, 0⟩) rfl
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q31 rfl
   have q118 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
   have q119 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q116 q117 (RankCircuits.Cash.L.packD _ _ q118)
   have q120 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1099511627775⟩) rfl
   have q121 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast p.n)
   have q122 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2)
   have q123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q97
   have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q123 q95
   have q125 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q92
   have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q103
   have q127 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q126 q107
   have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q111
   have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
   have q130 := @RankCircuits.Cash.Proof.ajs ℝ q5 q87 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
   have q131 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q121 (RankCircuits.Cash.Proof.normNeg _ _ _ q128 q129) q130
   have q132 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q131 (Stage.lower p)
   have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q133 q134
   have q136 := RankCircuits.Cash.L.negD _ _ 5 q135 (RankCircuits.Cash.L.packD _ _ q132)
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q31 rfl
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q86) rfl
   have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q140 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q120 q139 q136
   have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
   have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q142 q134
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q31 rfl
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q86) rfl
   have q146 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q87
   have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q145 q146
   have q148 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q116 q147 (RankCircuits.Cash.L.negD _ _ _ q143 q140)
   have q149 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨40, 0, 0⟩) rfl
   have q150 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q150 rfl
   let q152 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
   have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) (@Eq.refl Bool true)
   let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q152
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q154
   have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q153 q155
   have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
   have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q158 q134
   let q160 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q152)
   have q161 := RankCircuits.Cash.L.negD _ _ _ q159 (@RankCircuits.Cash.L.topD ℝ q5 q160)
   have q162 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q149 q156 q161
   have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q164 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q154 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q154 q163 (@RankCircuits.Cash.Proof.azl ℝ q5 q154)
   have q166 := fun (q85 : RankCircuits.Cash.L.D q87 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q113 q115 q164 _ _ _ _ q85 q119 q148 q162 (@Eq.refl Bool true)
   have q167 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Stage.N p)
   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @RankCircuits.Cash.Proof.aj ℝ q5 q87 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
   have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q121 (RankCircuits.Cash.Proof.normNeg _ _ _ q167 q168) q169
   have q171 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q170 (Stage.cast_N p)
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @RankCircuits.Cash.Proof.left1 ℝ _ q87 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q83 RankCircuits.Cash.Proof.z q87 q172
     (@RankCircuits.Cash.Proof.azr ℝ q5 q87)
   let q174 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q83) 1 RankCircuits.Cash.Proof.eps
   have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azl ℝ q5 q154)
   have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
   have q180 := @RankCircuits.Cash.Proof.both ℝ _ q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q152) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) q154 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q177 q178 q134
   let q181 := RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q152)
   have q182 := RankCircuits.Cash.L.negD _ _ _ q180 (@RankCircuits.Cash.L.topD ℝ q5 q181)
   have q184 := fun (q82 : RankCircuits.Cash.L.D q83 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q84 q173 q176 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q166) q82 (RankCircuits.Cash.L.packD _ _ q171) q182 (@Eq.refl Bool true)
   have q186 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q81 _ _ _ (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q184) q78 rfl
   have q188 := fun (q74 : RankCircuits.Cash.L.D q75 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.refute _ _ q184) q74 rfl
   have q190 := fun (q70 : RankCircuits.Cash.L.D q71 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q70 rfl
   have q192 := fun (q66 : RankCircuits.Cash.L.D q67 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q69 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q184) q66 rfl
   have q194 := fun (q62 : RankCircuits.Cash.L.D q63 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q192) q62 rfl
   have q196 := fun (q58 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q184) q58 rfl
   have q198 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q54 rfl
   have q200 := fun (q50 : RankCircuits.Cash.L.D q51 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q198) (RankCircuits.Cash.L.refute _ _ q184) q50 rfl
   have q202 := fun (q46 : RankCircuits.Cash.L.D q47 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q200) (RankCircuits.Cash.L.refute _ _ q200) q46 rfl
   have q204 := fun (q42 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q202) (RankCircuits.Cash.L.refute _ _ q202) q42 rfl
   have q206 := fun (q38 : RankCircuits.Cash.L.D q39 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q204) (RankCircuits.Cash.L.refute _ _ q184) q38 rfl
   have q208 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.refute _ _ q206) q34 rfl
   have q210 := fun (q30 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q208) (RankCircuits.Cash.L.refute _ _ q208) q30 rfl
   have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q167) q81
   have q212 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q211 q167 q77
   have q213 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q212 q73
   have q214 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q213 q167 q69
   have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q65
   have q216 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q215 q167 q61
   have q217 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q216 q57
   have q218 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q217 q167 q53
   have q219 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q218 q49
   have q220 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q219 q45
   have q221 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q220 q167 q41
   have q222 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q221 q37
   have q223 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q222 q33
   have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q224
   have q226 := @RankCircuits.Cash.Proof.aj ℝ q5 q27 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
   have q227 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q223 q225 q226
   have q228 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q227 (Stage.cast_A p)
   have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q229 (@RankCircuits.Cash.Proof.azr ℝ q5 q27)
   let q231 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
   let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
   have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q5 q234)
   let q236 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231
   let q237 := RankCircuits.Cash.Proof.node q234 q236
   have q239 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q28 q29 q230 q235 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q210) q25 (RankCircuits.Cash.L.packD _ _ q228)
     (@RankCircuits.Cash.L.topD ℝ q5 q237) (@Eq.refl Bool true)
   let q241 := RankCircuits.Cash.Proof.pre q10 1 (RankCircuits.Cash.Proof.pre q11 1 q22)
   let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
   let q244 : ℝ := Nat.cast q2
   let q245 := RankCircuits.Cash.Proof.pre q244 1 RankCircuits.Cash.Proof.eps
   let q246 := RankCircuits.Cash.Proof.pre q21 1 q245
   let q247 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q246
   let q248 := RankCircuits.Cash.Proof.node q242 q247
   have q249 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q248
   let q251 := RankCircuits.Cash.Proof.pre (capacity r q2) 1 RankCircuits.Cash.Proof.eps
   let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
   have q253 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q252
   let q255 := RankCircuits.Cash.Proof.pre q3 80000 q6
   let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
   have q257 := RankCircuits.Cash.Proof.preL q3 _ _ _ 80000 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
   let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 80000 RankCircuits.Cash.Proof.eps)
   have q261 := RankCircuits.Cash.Proof.preB q3 _ _ _ 40000 40000 q31
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
   let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 40000 RankCircuits.Cash.Proof.eps)
   have q265 := RankCircuits.Cash.Proof.preB q3 _ _ _ 20000 20000 q31
   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
   let q268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20000 RankCircuits.Cash.Proof.eps)
   have q269 := RankCircuits.Cash.Proof.preB q3 _ _ _ 10000 10000 q31
   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q269 rfl
   let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10000 RankCircuits.Cash.Proof.eps)
   have q273 := RankCircuits.Cash.Proof.preB q3 _ _ _ 5000 5000 q31
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
   let q276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5000 RankCircuits.Cash.Proof.eps)
   have q277 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2500 2500 q31
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
   let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2500 RankCircuits.Cash.Proof.eps)
   have q281 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1250 1250 q31
   have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
   let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1250 RankCircuits.Cash.Proof.eps)
   have q285 := RankCircuits.Cash.Proof.preB q3 _ _ _ 625 625 q31
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
   let q288 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 625 RankCircuits.Cash.Proof.eps)
   have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 624 1 q31) rfl
   let q291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 624 RankCircuits.Cash.Proof.eps)
   have q292 := RankCircuits.Cash.Proof.preB q3 _ _ _ 312 312 q31
   have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
   let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 312 RankCircuits.Cash.Proof.eps)
   have q296 := RankCircuits.Cash.Proof.preB q3 _ _ _ 156 156 q31
   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q296 rfl
   let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 156 RankCircuits.Cash.Proof.eps)
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 78 78 q31) rfl
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 78 RankCircuits.Cash.Proof.eps)
   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 39 39 q31) rfl
   let q305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 39 RankCircuits.Cash.Proof.eps)
   have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 38 1 q31) rfl
   let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 38 RankCircuits.Cash.Proof.eps)
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 19 19 q31) rfl
   let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 19 RankCircuits.Cash.Proof.eps)
   have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 1 q31) rfl
   let q314 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 18 RankCircuits.Cash.Proof.eps)
   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q31) rfl
   let q317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 RankCircuits.Cash.Proof.eps)
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q31) rfl
   let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 RankCircuits.Cash.Proof.eps)
   have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q31) rfl
   let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
   have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q31) rfl
   let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q31) rfl
   have q328 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q134) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
   have q330 := fun (q325 : RankCircuits.Cash.L.D q326 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q327 1 1 _ (RankCircuits.Cash.L.packD _ _ q328) (RankCircuits.Cash.L.packD _ _ q328) q325 rfl
   have q332 := fun (q322 : RankCircuits.Cash.L.D q323 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q324 _ _ _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.refute _ _ q330) q322 rfl
   have q334 := fun (q319 : RankCircuits.Cash.L.D q320 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q321 _ _ _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.refute _ _ q332) q319 rfl
   have q336 := fun (q316 : RankCircuits.Cash.L.D q317 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q318 _ 1 _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.packD _ _ q328) q316 rfl
   have q338 := fun (q313 : RankCircuits.Cash.L.D q314 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q315 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q336) q313 rfl
   have q340 := fun (q310 : RankCircuits.Cash.L.D q311 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q312 _ 1 _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.packD _ _ q328) q310 rfl
   have q342 := fun (q307 : RankCircuits.Cash.L.D q308 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q309 _ _ _ (RankCircuits.Cash.L.refute _ _ q340) (RankCircuits.Cash.L.refute _ _ q340) q307 rfl
   have q344 := fun (q304 : RankCircuits.Cash.L.D q305 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q306 _ 1 _ (RankCircuits.Cash.L.refute _ _ q342) (RankCircuits.Cash.L.packD _ _ q328) q304 rfl
   have q346 := fun (q301 : RankCircuits.Cash.L.D q302 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q303 _ _ _ (RankCircuits.Cash.L.refute _ _ q344) (RankCircuits.Cash.L.refute _ _ q344) q301 rfl
   have q348 := fun (q298 : RankCircuits.Cash.L.D q299 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q300 _ _ _ (RankCircuits.Cash.L.refute _ _ q346) (RankCircuits.Cash.L.refute _ _ q346) q298 rfl
   have q350 := fun (q294 : RankCircuits.Cash.L.D q295 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q297 _ _ _ (RankCircuits.Cash.L.refute _ _ q348) (RankCircuits.Cash.L.refute _ _ q348) q294 rfl
   have q352 := fun (q290 : RankCircuits.Cash.L.D q291 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q293 _ _ _ (RankCircuits.Cash.L.refute _ _ q350) (RankCircuits.Cash.L.refute _ _ q350) q290 rfl
   have q354 := fun (q287 : RankCircuits.Cash.L.D q288 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q289 _ 1 _ (RankCircuits.Cash.L.refute _ _ q352) (RankCircuits.Cash.L.packD _ _ q328) q287 rfl
   have q356 := fun (q283 : RankCircuits.Cash.L.D q284 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q286 _ _ _ (RankCircuits.Cash.L.refute _ _ q354) (RankCircuits.Cash.L.refute _ _ q354) q283 rfl
   have q358 := fun (q279 : RankCircuits.Cash.L.D q280 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q282 _ _ _ (RankCircuits.Cash.L.refute _ _ q356) (RankCircuits.Cash.L.refute _ _ q356) q279 rfl
   have q360 := fun (q275 : RankCircuits.Cash.L.D q276 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q278 _ _ _ (RankCircuits.Cash.L.refute _ _ q358) (RankCircuits.Cash.L.refute _ _ q358) q275 rfl
   have q362 := fun (q271 : RankCircuits.Cash.L.D q272 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q274 _ _ _ (RankCircuits.Cash.L.refute _ _ q360) (RankCircuits.Cash.L.refute _ _ q360) q271 rfl
   have q364 := fun (q267 : RankCircuits.Cash.L.D q268 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q270 _ _ _ (RankCircuits.Cash.L.refute _ _ q362) (RankCircuits.Cash.L.refute _ _ q362) q267 rfl
   have q366 := fun (q263 : RankCircuits.Cash.L.D q264 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q266 _ _ _ (RankCircuits.Cash.L.refute _ _ q364) (RankCircuits.Cash.L.refute _ _ q364) q263 rfl
   have q368 := fun (q259 : RankCircuits.Cash.L.D q260 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q262 _ _ _ (RankCircuits.Cash.L.refute _ _ q366) (RankCircuits.Cash.L.refute _ _ q366) q259 rfl
   let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q371 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q370
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q31) rfl
   have q373 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q326 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q327)
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q372
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q31) rfl
   have q375 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q373 q374
   have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q31) rfl
   have q377 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q375 q376
   have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q31) rfl
   have q379 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q377 q378
   have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 24 q31) rfl
   have q381 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q379 q380
   have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 48 48 q31) rfl
   have q383 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q381 q382
   have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 96 1 q31) rfl
   have q385 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q383 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q384
   have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 97 97 q31) rfl
   have q387 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q385 q386
   have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 194 1 q31) rfl
   have q389 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q387 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q388
   have q390 := RankCircuits.Cash.Proof.preB q3 _ _ _ 195 195 q31
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
   have q392 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q389 q391
   have q393 := RankCircuits.Cash.Proof.preB q3 _ _ _ 390 390 q31
   have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q393 rfl
   have q395 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q392 q394
   have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 780 1 q31) rfl
   have q397 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q395 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q396
   have q398 := RankCircuits.Cash.Proof.preB q3 _ _ _ 781 781 q31
   have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 rfl
   have q400 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q397 q399
   have q401 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1562 1562 q31
   have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
   have q403 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q400 q402
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3124 1 q31) rfl
   have q405 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q403 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q404
   have q406 := RankCircuits.Cash.Proof.preB q3 _ _ _ 3125 3125 q31
   have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
   have q408 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q405 q407
   have q409 := RankCircuits.Cash.Proof.preB q3 _ _ _ 6250 6250 q31
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
   have q411 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q408 q410
   have q412 := RankCircuits.Cash.Proof.preB q3 _ _ _ 12500 12500 q31
   have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q412 rfl
   have q414 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q411 q413
   have q415 := RankCircuits.Cash.Proof.preB q3 _ _ _ 25000 25000 q31
   have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q415 rfl
   have q417 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q414 q416
   have q418 := RankCircuits.Cash.Proof.preB q3 _ _ _ 50000 50000 q31
   have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q418 rfl
   have q420 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q417 q419
   let q421 := q3 ^ 100000
   let q422 := q421⁻¹
   have q423 := RankCircuits.Cash.Proof.invOther _ _ _ _ q420 q420 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q422)
   have q424 := RankCircuits.Cash.L.linkGiven _ _ _ q423 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
   let q426 := RankCircuits.Cash.Proof.pre q422 1 RankCircuits.Cash.Proof.eps
   have q427 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q421)
   let q433 := RankCircuits.Cash.Proof.pre q3 100000 RankCircuits.Cash.Proof.eps
   have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q435 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q433)
   have q436 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q420 q434) q435
   let q440 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 50000 RankCircuits.Cash.Proof.eps)
   let q442 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25000 RankCircuits.Cash.Proof.eps)
   let q444 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12500 RankCircuits.Cash.Proof.eps)
   let q446 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6250 RankCircuits.Cash.Proof.eps)
   let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3125 RankCircuits.Cash.Proof.eps)
   let q450 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3124 RankCircuits.Cash.Proof.eps)
   let q452 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1562 RankCircuits.Cash.Proof.eps)
   let q454 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 781 RankCircuits.Cash.Proof.eps)
   let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 780 RankCircuits.Cash.Proof.eps)
   let q458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 390 RankCircuits.Cash.Proof.eps)
   let q460 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 195 RankCircuits.Cash.Proof.eps)
   let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 194 RankCircuits.Cash.Proof.eps)
   let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 97 RankCircuits.Cash.Proof.eps)
   let q466 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 96 RankCircuits.Cash.Proof.eps)
   let q468 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 48 RankCircuits.Cash.Proof.eps)
   let q470 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
   let q472 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
   let q474 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
   let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
   have q478 := fun (q475 : RankCircuits.Cash.L.D q476 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q372 _ 1 _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.packD _ _ q328) q475 rfl
   have q480 := fun (q473 : RankCircuits.Cash.L.D q474 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q374 _ _ _ (RankCircuits.Cash.L.refute _ _ q478) (RankCircuits.Cash.L.refute _ _ q478) q473 rfl
   have q482 := fun (q471 : RankCircuits.Cash.L.D q472 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q376 _ _ _ (RankCircuits.Cash.L.refute _ _ q480) (RankCircuits.Cash.L.refute _ _ q480) q471 rfl
   have q484 := fun (q469 : RankCircuits.Cash.L.D q470 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q378 _ _ _ (RankCircuits.Cash.L.refute _ _ q482) (RankCircuits.Cash.L.refute _ _ q482) q469 rfl
   have q486 := fun (q467 : RankCircuits.Cash.L.D q468 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q380 _ _ _ (RankCircuits.Cash.L.refute _ _ q484) (RankCircuits.Cash.L.refute _ _ q484) q467 rfl
   have q488 := fun (q465 : RankCircuits.Cash.L.D q466 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q382 _ _ _ (RankCircuits.Cash.L.refute _ _ q486) (RankCircuits.Cash.L.refute _ _ q486) q465 rfl
   have q490 := fun (q463 : RankCircuits.Cash.L.D q464 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q384 _ 1 _ (RankCircuits.Cash.L.refute _ _ q488) (RankCircuits.Cash.L.packD _ _ q328) q463 rfl
   have q492 := fun (q461 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q386 _ _ _ (RankCircuits.Cash.L.refute _ _ q490) (RankCircuits.Cash.L.refute _ _ q490) q461 rfl
   have q494 := fun (q459 : RankCircuits.Cash.L.D q460 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q388 _ 1 _ (RankCircuits.Cash.L.refute _ _ q492) (RankCircuits.Cash.L.packD _ _ q328) q459 rfl
   have q496 := fun (q457 : RankCircuits.Cash.L.D q458 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q391 _ _ _ (RankCircuits.Cash.L.refute _ _ q494) (RankCircuits.Cash.L.refute _ _ q494) q457 rfl
   have q498 := fun (q455 : RankCircuits.Cash.L.D q456 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q394 _ _ _ (RankCircuits.Cash.L.refute _ _ q496) (RankCircuits.Cash.L.refute _ _ q496) q455 rfl
   have q500 := fun (q453 : RankCircuits.Cash.L.D q454 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q396 _ 1 _ (RankCircuits.Cash.L.refute _ _ q498) (RankCircuits.Cash.L.packD _ _ q328) q453 rfl
   have q502 := fun (q451 : RankCircuits.Cash.L.D q452 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q399 _ _ _ (RankCircuits.Cash.L.refute _ _ q500) (RankCircuits.Cash.L.refute _ _ q500) q451 rfl
   have q504 := fun (q449 : RankCircuits.Cash.L.D q450 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q402 _ _ _ (RankCircuits.Cash.L.refute _ _ q502) (RankCircuits.Cash.L.refute _ _ q502) q449 rfl
   have q506 := fun (q447 : RankCircuits.Cash.L.D q448 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q404 _ 1 _ (RankCircuits.Cash.L.refute _ _ q504) (RankCircuits.Cash.L.packD _ _ q328) q447 rfl
   have q508 := fun (q445 : RankCircuits.Cash.L.D q446 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q407 _ _ _ (RankCircuits.Cash.L.refute _ _ q506) (RankCircuits.Cash.L.refute _ _ q506) q445 rfl
   have q510 := fun (q443 : RankCircuits.Cash.L.D q444 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q410 _ _ _ (RankCircuits.Cash.L.refute _ _ q508) (RankCircuits.Cash.L.refute _ _ q508) q443 rfl
   have q512 := fun (q441 : RankCircuits.Cash.L.D q442 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q413 _ _ _ (RankCircuits.Cash.L.refute _ _ q510) (RankCircuits.Cash.L.refute _ _ q510) q441 rfl
   have q514 := fun (q439 : RankCircuits.Cash.L.D q440 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q416 _ _ _ (RankCircuits.Cash.L.refute _ _ q512) (RankCircuits.Cash.L.refute _ _ q512) q439 rfl
   have q516 := fun (q438 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q433) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q419 _ _ _ (RankCircuits.Cash.L.refute _ _ q514) (RankCircuits.Cash.L.refute _ _ q514) q438 rfl
   have q517 := RankCircuits.Cash.L.negD _ _ _ q434 (RankCircuits.Cash.L.refute _ _ q516)
   have q519 := fun (q432 : q421 ≤ 0) => have q437 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q436 q432 :); have q518 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q437) q517 :);
     (RankCircuits.Cash.L.botD _ q518 :)
   have q520 := fun (q425 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426) 6) => have q431 := (fun (q428 : 0 < q422) => have q429 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
     (@RankCircuits.Cash.Proof.normSub ℝ _ q422 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q422) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q134) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q428 :);
     have q430 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q429) q425 :); (RankCircuits.Cash.L.botD _ q430 :) :); (Or.elim (And.left (And.right q427)) q431 q519 :)
   have q521 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (I r))
   have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q426) (@Eq.refl Bool true)
   have q523 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q422 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426)
     (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q422) q522
   have q524 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q421) q523
   have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q426 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q526 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q421) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q426) q524 q525
   have q527 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q521 q526 (@RankCircuits.Cash.Proof.aj ℝ _ q370 _)
   have q528 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q527 (@I_reserve p r)
   have q529 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q426 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q530 := @RankCircuits.Cash.Proof.left1 ℝ _ q370 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q426) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426) RankCircuits.Cash.Proof.z q370 q529 (@RankCircuits.Cash.Proof.azr ℝ q5 q370)
   let q531 := RankCircuits.Cash.Proof.pre (Real.log q421⁻¹) 1 RankCircuits.Cash.Proof.eps
   have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q531 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q533 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q370) 1 RankCircuits.Cash.Proof.eps
   let q534 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q533
   have q535 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q532 (@RankCircuits.Cash.Proof.azl ℝ q5 q534)
   have q536 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q531 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q533 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q538 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q536 q537 q134
   let q539 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q531
   let q540 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q533
   let q541 := RankCircuits.Cash.Proof.node q539 q540
   have q542 := RankCircuits.Cash.L.negD _ _ _ q538 (@RankCircuits.Cash.L.topD ℝ q5 q541)
   have q544 := fun (q369 : RankCircuits.Cash.L.D q370 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q371 q424 q530 q535 _ _ 5 7 q369 (RankCircuits.Cash.L.refute _ _ q520) (RankCircuits.Cash.L.packD _ _ q528) q542
     (@Eq.refl Bool true)
   have q546 := fun (q254 : RankCircuits.Cash.L.D q256 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q258 _ _ _ (RankCircuits.Cash.L.refute _ _ q368) (RankCircuits.Cash.L.refute _ _ q544) q254 (@Eq.refl Bool true)
   have q547 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (capacity r q2)
   have q548 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q326 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q327) q324
   have q549 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q548 q321
   have q550 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q549 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q318
   have q551 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q550 q315
   have q552 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q551 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q312
   have q553 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q552 q309
   have q554 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q553 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q306
   have q555 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q554 q303
   have q556 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q555 q300
   have q557 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q556 q297
   have q558 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q557 q293
   have q559 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q558 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q289
   have q560 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q559 q286
   have q561 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q560 q282
   have q562 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q561 q278
   have q563 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q562 q274
   have q564 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q563 q270
   have q565 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q564 q266
   have q566 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q565 q262
   have q567 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q566 q521 q258
   have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q569 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 ^ 80000 * Nat.cast (I r) :) q256 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255) q567 q568
   have q570 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q547 q569 (@RankCircuits.Cash.Proof.aj ℝ _ q252 _)
   have q572 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q256
   have q573 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q574 := @RankCircuits.Cash.Proof.left1 ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255) q256 RankCircuits.Cash.Proof.z q252 q573 (@RankCircuits.Cash.Proof.azr ℝ q5 q252)
   let q575 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q256) 1 RankCircuits.Cash.Proof.eps
   have q576 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q575 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q577 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q252) 1 RankCircuits.Cash.Proof.eps
   let q578 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q577
   have q579 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.azr ℝ q5 q578)
   let q580 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q575
   let q581 := RankCircuits.Cash.Proof.node q578 q580
   have q584 := @RankCircuits.Cash.Proof.preL ℝ _ q10 RankCircuits.Cash.Proof.eps q12 q12 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q12)
   have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q584 (@Eq.refl Bool true)
   have q586 := @RankCircuits.Cash.Proof.normMul ℝ _ q10 q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q14
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q11) q585
   have q587 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q586 q24
   have q588 := RankCircuits.Cash.Proof.preR q21 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q245)
   have q589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q588 rfl
   have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q245) rfl
   have q591 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q244) q590
   have q592 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q591 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q589
   have q593 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q587 q592 (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q247)
   have q594 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251
   have q596 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q242 q595) q247
   have q597 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q595) q596
   have q598 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q593 (RankCircuits.Cash.Proof.normNeg _ _ _ q547 q594) q597
   have q599 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q598 (@capacity_bound p r q2)
   have q600 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q600 (@RankCircuits.Cash.Proof.azr ℝ q5 q242)
   have q602 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q242 q595) q247 q252 q242 q248 q601 (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q247)
   have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q577 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q604 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
   let q605 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q604
   have q606 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q603 (@RankCircuits.Cash.Proof.azl ℝ q5 q605)
   have q607 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q577 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q604 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q609 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q607 q608 q134
   let q610 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q604
   let q611 := RankCircuits.Cash.Proof.node q578 q610
   have q612 := RankCircuits.Cash.L.negD _ _ _ q609 (@RankCircuits.Cash.L.topD ℝ q5 q611)
   have q615 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q617 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q618 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q616 q617
   have q619 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q89 q618)
   have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q31 rfl
   have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q150 rfl
   have q622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q623 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q615 q622 q619
   have q624 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q623
   have q625 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨480453020073390565886329759938879, 0, 24999999⟩) rfl
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨480453020073390565886329759938879, 0, 24999999⟩) (⟨480453020073390565886329759938879, 0, 24999999⟩) q31 rfl
   have q627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨480453020073390565886329759938879, 0, 24999999⟩) (⟨0, 27725887199998059049266564, 0⟩) q150 rfl
   have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q627 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q629 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q624 q625 q628
   let q631 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 625 RankCircuits.Cash.Proof.eps)
   let q632 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q631) 1 RankCircuits.Cash.Proof.eps
   let q633 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q632
   let q634 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 624 RankCircuits.Cash.Proof.eps)
   let q635 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q634) 1 RankCircuits.Cash.Proof.eps
   let q636 := RankCircuits.Cash.Proof.node q633 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q635) q236)
   have q637 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q634
   have q638 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q631
   have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 624 1 q31) rfl
   let q640 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q635
   let q641 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231
   have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q635 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q643 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q635) q236 q640 q641 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q642 q232 q134
   have q644 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q643 (@RankCircuits.Cash.Proof.azr ℝ q5 q633)
   have q645 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q637 q29 q638 q639 (@RankCircuits.Cash.Proof.aj ℝ q5 q640 q641) q644
   have q648 := RankCircuits.Cash.Proof.preB q21 _ _ _ 312 312 q31
   have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q648 rfl
   let q651 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 312 RankCircuits.Cash.Proof.eps)
   have q652 := RankCircuits.Cash.Proof.preB q21 _ _ _ 156 156 q31
   have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q652 rfl
   let q655 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 156 RankCircuits.Cash.Proof.eps)
   have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 78 78 q31) rfl
   let q658 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 78 RankCircuits.Cash.Proof.eps)
   have q659 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 39 39 q31) rfl
   let q661 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 39 RankCircuits.Cash.Proof.eps)
   have q662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 38 1 q31) rfl
   let q664 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 38 RankCircuits.Cash.Proof.eps)
   have q665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 19 19 q31) rfl
   let q667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 19 RankCircuits.Cash.Proof.eps)
   have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 18 1 q31) rfl
   let q670 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 18 RankCircuits.Cash.Proof.eps)
   have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 9 9 q31) rfl
   let q673 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 9 RankCircuits.Cash.Proof.eps)
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 8 1 q31) rfl
   let q676 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 8 RankCircuits.Cash.Proof.eps)
   have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 4 4 q31) rfl
   let q679 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 4 RankCircuits.Cash.Proof.eps)
   have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 2 2 q31) rfl
   let q682 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 2 RankCircuits.Cash.Proof.eps)
   have q683 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q21 _ _ _ 1 1 q31) rfl
   have q685 := fun (q681 : RankCircuits.Cash.L.D q682 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q683 _ _ _ (RankCircuits.Cash.L.refute _ _ q239) (RankCircuits.Cash.L.refute _ _ q239) q681 rfl
   have q687 := fun (q678 : RankCircuits.Cash.L.D q679 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q680 _ _ _ (RankCircuits.Cash.L.refute _ _ q685) (RankCircuits.Cash.L.refute _ _ q685) q678 rfl
   have q689 := fun (q675 : RankCircuits.Cash.L.D q676 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q677 _ _ _ (RankCircuits.Cash.L.refute _ _ q687) (RankCircuits.Cash.L.refute _ _ q687) q675 rfl
   have q691 := fun (q672 : RankCircuits.Cash.L.D q673 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q674 _ _ _ (RankCircuits.Cash.L.refute _ _ q689) (RankCircuits.Cash.L.refute _ _ q239) q672 rfl
   have q693 := fun (q669 : RankCircuits.Cash.L.D q670 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q671 _ _ _ (RankCircuits.Cash.L.refute _ _ q691) (RankCircuits.Cash.L.refute _ _ q691) q669 rfl
   have q695 := fun (q666 : RankCircuits.Cash.L.D q667 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q668 _ _ _ (RankCircuits.Cash.L.refute _ _ q693) (RankCircuits.Cash.L.refute _ _ q239) q666 rfl
   have q697 := fun (q663 : RankCircuits.Cash.L.D q664 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q665 _ _ _ (RankCircuits.Cash.L.refute _ _ q695) (RankCircuits.Cash.L.refute _ _ q695) q663 rfl
   have q699 := fun (q660 : RankCircuits.Cash.L.D q661 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q662 _ _ _ (RankCircuits.Cash.L.refute _ _ q697) (RankCircuits.Cash.L.refute _ _ q239) q660 rfl
   have q701 := fun (q657 : RankCircuits.Cash.L.D q658 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q659 _ _ _ (RankCircuits.Cash.L.refute _ _ q699) (RankCircuits.Cash.L.refute _ _ q699) q657 rfl
   have q703 := fun (q654 : RankCircuits.Cash.L.D q655 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q656 _ _ _ (RankCircuits.Cash.L.refute _ _ q701) (RankCircuits.Cash.L.refute _ _ q701) q654 rfl
   have q705 := fun (q650 : RankCircuits.Cash.L.D q651 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q653 _ _ _ (RankCircuits.Cash.L.refute _ _ q703) (RankCircuits.Cash.L.refute _ _ q703) q650 rfl
   have q707 := fun (q647 : RankCircuits.Cash.L.D q634 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q649 _ _ _ (RankCircuits.Cash.L.refute _ _ q705) (RankCircuits.Cash.L.refute _ _ q705) q647 rfl
   have q709 := fun (q646 : RankCircuits.Cash.L.D q631 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q639 _ _ _ (RankCircuits.Cash.L.refute _ _ q707) (RankCircuits.Cash.L.refute _ _ q239) q646 rfl
   have q710 := @RankCircuits.Cash.L.weaken ℝ _ q631 1 3 rfl (RankCircuits.Cash.L.refute _ _ q709)
   have q712 := fun (q630 : RankCircuits.Cash.L.D q636 3) => RankCircuits.Cash.L.orClash _ _ _ _ q645 q710 q630
   have q713 := @RankCircuits.Cash.L.unpackD ℝ q5 q636 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q712)
   have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000, 0, 0⟩) (⟨32000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q632) (@Eq.refl Bool true)
   have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32000000000, 0, 0⟩) (⟨0, 32000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) (@Eq.refl Bool true)
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32000000000, 0, 0⟩) (⟨0, 32000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q717 := RankCircuits.Cash.Proof.leaf ⟨0, 32000000000, 0⟩ q635
   let q718 := RankCircuits.Cash.Proof.leaf ⟨0, 32000000000, 0⟩ q231
   have q719 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q715 q716 (@RankCircuits.Cash.Proof.aj ℝ q5 q717 q718)
   let q720 := RankCircuits.Cash.Proof.leaf ⟨32000000000, 0, 0⟩ q632
   have q721 := @RankCircuits.Cash.Proof.aj ℝ q5 q720 (RankCircuits.Cash.Proof.node q717 q718)
   have q722 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q714 q719 q721
   have q723 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q629 (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q722) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q720 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q720)
     (@RankCircuits.Cash.Proof.right0 ℝ _ q717 q718 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q717) (@RankCircuits.Cash.Proof.aj ℝ _ _ q718)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q724 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q311
   have q725 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q308
   let q726 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q311) 1 RankCircuits.Cash.Proof.eps
   have q727 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q726 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q728 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q726 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q729 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q308) 1 RankCircuits.Cash.Proof.eps
   let q730 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q729
   have q731 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q728 (@RankCircuits.Cash.Proof.azr ℝ q5 q730)
   have q732 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q724 q725 q309 q727 q731
   have q733 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q732)
   have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q729) (@Eq.refl Bool true)
   have q735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q726) (@Eq.refl Bool true)
   let q736 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q729
   let q737 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q726
   have q738 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q734 q735 (@RankCircuits.Cash.Proof.aj ℝ q5 q736 q737)
   have q739 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q723 (RankCircuits.Cash.Proof.heqMul _ _ _ q733 q738) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q736 q737 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q736) (@RankCircuits.Cash.Proof.aj ℝ _ _ q737)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q740 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12500 RankCircuits.Cash.Proof.eps)
   have q741 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q740
   let q742 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 25000 RankCircuits.Cash.Proof.eps)
   have q743 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q742
   have q744 := RankCircuits.Cash.Proof.preB p.L _ _ _ 12500 12500 q31
   have q745 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q744 rfl
   let q746 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q740) 1 RankCircuits.Cash.Proof.eps
   have q747 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q746 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q748 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q746 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q749 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q742) 1 RankCircuits.Cash.Proof.eps
   let q750 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q749
   have q751 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q748 (@RankCircuits.Cash.Proof.azr ℝ q5 q750)
   have q752 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q741 q743 q745 q747 q751
   have q753 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q752)
   have q754 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) (@Eq.refl Bool true)
   have q755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q746) (@Eq.refl Bool true)
   let q756 := RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ q749
   let q757 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q746
   have q758 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q755 (@RankCircuits.Cash.Proof.aj ℝ q5 q756 q757)
   have q759 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q667
   have q760 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q664
   let q761 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q667) 1 RankCircuits.Cash.Proof.eps
   have q762 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q761 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q763 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q761 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q764 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q664) 1 RankCircuits.Cash.Proof.eps
   let q765 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q764
   have q766 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q763 (@RankCircuits.Cash.Proof.azr ℝ q5 q765)
   have q767 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q759 q760 q665 q762 q766
   have q768 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q767)
   have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512000000000, 0, 0⟩) (⟨512000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q764) (@Eq.refl Bool true)
   have q770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512000000000, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q761) (@Eq.refl Bool true)
   let q771 := RankCircuits.Cash.Proof.leaf ⟨512000000000, 0, 0⟩ q764
   let q772 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000000000, 0⟩ q761
   have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.aj ℝ q5 q771 q772)
   have q774 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q753 q758) (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q773) (@RankCircuits.Cash.Proof.left0 ℝ _ q756 q757 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q771 q772 q756 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q756 q771) (@RankCircuits.Cash.Proof.aj ℝ _ _ q772)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q757))
   let q775 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨480453020073390565886329759938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q720) q736
   let q776 := RankCircuits.Cash.Proof.node q756 q771
   let q777 := RankCircuits.Cash.Proof.node q775 q776
   have q778 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q775 q776) (@RankCircuits.Cash.Proof.aj ℝ q5 q777 q772)
   let q779 := RankCircuits.Cash.Proof.node q777 q772
   let q780 := RankCircuits.Cash.Proof.node q737 q757
   have q781 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q778 (@RankCircuits.Cash.Proof.aj ℝ q5 q737 q757) (@RankCircuits.Cash.Proof.aj ℝ q5 q779 q780)
   let q782 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q717
   have q783 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q779 q780) (RankCircuits.Cash.Proof.node q782 q718)
   have q784 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q781 q783
   have q785 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q739 q774 q784
   have q786 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q280
   have q787 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q276
   let q788 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q280) 1 RankCircuits.Cash.Proof.eps
   have q789 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q788 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q788 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q791 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q276) 1 RankCircuits.Cash.Proof.eps
   let q792 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q791
   have q793 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q790 (@RankCircuits.Cash.Proof.azr ℝ q5 q792)
   have q794 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q786 q787 q278 q789 q793
   have q795 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q794)
   have q796 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q791) (@Eq.refl Bool true)
   have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q788) (@Eq.refl Bool true)
   let q798 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q791
   let q799 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q788
   have q800 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q796 q797 (@RankCircuits.Cash.Proof.aj ℝ q5 q798 q799)
   have q801 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q67
   have q802 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q63
   let q803 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q67) 1 RankCircuits.Cash.Proof.eps
   have q804 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q803 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q805 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q803 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q806 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q63) 1 RankCircuits.Cash.Proof.eps
   let q807 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q806
   have q808 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q805 (@RankCircuits.Cash.Proof.azr ℝ q5 q807)
   have q809 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q801 q802 q65 q804 q808
   have q810 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q809)
   have q811 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639999999999968, 0, 0⟩) (⟨639999999999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q806) (@Eq.refl Bool true)
   have q812 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨639999999999968, 0, 0⟩) (⟨0, 1279999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q803) (@Eq.refl Bool true)
   let q813 := RankCircuits.Cash.Proof.leaf ⟨639999999999968, 0, 0⟩ q806
   let q814 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999936, 0⟩ q803
   have q815 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q811 q812 (@RankCircuits.Cash.Proof.aj ℝ q5 q813 q814)
   have q816 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q795 q800) (RankCircuits.Cash.Proof.heqMul _ _ _ q810 q815) (@RankCircuits.Cash.Proof.left0 ℝ _ q798 q799 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q813 q814 q798 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q798 q813) (@RankCircuits.Cash.Proof.aj ℝ _ _ q814)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q799))
   have q817 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q59
   have q818 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q55
   let q819 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
   have q820 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q819 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q821 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q819 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q822 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
   let q823 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q822
   have q824 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q821 (@RankCircuits.Cash.Proof.azr ℝ q5 q823)
   have q825 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q817 q818 q57 q820 q824
   have q826 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q825)
   have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319999999999984, 0, 0⟩) (⟨319999999999984, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) (@Eq.refl Bool true)
   have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319999999999984, 0, 0⟩) (⟨0, 639999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q819) (@Eq.refl Bool true)
   let q829 := RankCircuits.Cash.Proof.leaf ⟨319999999999984, 0, 0⟩ q822
   let q830 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999968, 0⟩ q819
   have q831 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q827 q828 (@RankCircuits.Cash.Proof.aj ℝ q5 q829 q830)
   let q832 := RankCircuits.Cash.Proof.node q798 q813
   let q833 := RankCircuits.Cash.Proof.node q832 q829
   have q834 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q832 q829) (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q814)
   let q835 := RankCircuits.Cash.Proof.node q833 q814
   have q836 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q834 (@RankCircuits.Cash.Proof.aj ℝ q5 q835 q799)
   have q837 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q835 q799) q830
   have q838 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q836 q837
   have q839 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q816 (RankCircuits.Cash.Proof.heqMul _ _ _ q826 q831) q838
   have q842 := fun (q840 : RankCircuits.Cash.L.D q181 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q84 q173 q176 _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q5 q87) (@RankCircuits.Cash.L.topD ℝ q5 q83)
     (RankCircuits.Cash.L.packD _ _ q171) (@RankCircuits.Cash.L.negD ℝ _ q181 _ 3 q180 q840) rfl
   have q843 := @RankCircuits.Cash.L.unpackD ℝ q5 q181 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q842)
   have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999999999999300, 0, 0⟩) (⟨9999999999999300, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) (@Eq.refl Bool true)
   have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999999999999300, 0, 0⟩) (⟨0, 9999999999999300, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
   let q846 := RankCircuits.Cash.Proof.leaf ⟨0, 9999999999999300, 0⟩ q152
   have q847 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨9999999999999300, 0, 0⟩ q174) q846
   have q848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q844 q845 q847
   let q850 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q71) 1 RankCircuits.Cash.Proof.eps
   let q851 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q850
   let q852 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q803)) q851
   have q853 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q71
   have q854 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q850 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q855 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q803
   have q856 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azl ℝ q5 q855)
   have q857 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q856 q854 (@RankCircuits.Cash.Proof.azr ℝ q5 q855)
   have q858 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q853 q84 q801 q69 (@RankCircuits.Cash.Proof.ajs ℝ q5 q851 q179) q857
   have q859 := @RankCircuits.Cash.L.weaken ℝ _ q67 1 3 rfl (RankCircuits.Cash.L.refute _ _ q192)
   have q860 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q850 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q861 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q803 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q862 := @RankCircuits.Cash.Proof.both ℝ _ q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q803) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) q855 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q177 q861 q134
   have q863 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q862 q860 q134
   have q865 := fun (q849 : RankCircuits.Cash.L.D q852 3) => RankCircuits.Cash.L.orClash _ _ _ _ q858 q859 (RankCircuits.Cash.L.negD _ _ _ q863 q849)
   have q866 := @RankCircuits.Cash.L.unpackD ℝ q5 q852 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q865)
   have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279999999999936, 0⟩) (⟨0, 1279999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   have q868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279999999999936, 0⟩) (⟨0, 1279999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q869 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279999999999936, 0⟩) (⟨1279999999999936, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q803) rfl
   let q870 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999936, 0⟩ q174
   let q871 := RankCircuits.Cash.Proof.leaf ⟨1279999999999936, 0, 0⟩ q803
   have q872 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q868 q869 (@RankCircuits.Cash.Proof.aj ℝ q5 q870 q871)
   let q873 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999936, 0⟩ q850
   have q874 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q870 q871) q873
   have q875 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q872 q867 q874
   have q876 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨9999999999999300, 0, 0⟩) (⟨0, 1279999999999936, 0⟩) (⟨8719999999999364, 0, 0⟩) rfl
   let q877 := RankCircuits.Cash.Proof.leaf ⟨8719999999999364, 0, 0⟩ q174
   have q878 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q876 (@RankCircuits.Cash.Proof.aj ℝ q5 q877 q871)
   let q879 := RankCircuits.Cash.Proof.node q873 q846
   have q880 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q877 q871) q879
   have q881 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q878 (@RankCircuits.Cash.Proof.ajs ℝ q5 q846 q873) q880
   have q882 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q843 q848) (RankCircuits.Cash.Proof.heqMul _ _ _ q866 q875) q881
   let q884 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q75) 1 RankCircuits.Cash.Proof.eps
   let q885 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
   let q886 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q885
   let q887 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q884)) q886
   have q888 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q79
   have q889 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q75
   have q890 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q885 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q891 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q884
   have q892 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azl ℝ q5 q891)
   have q893 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q892 q890 (@RankCircuits.Cash.Proof.azr ℝ q5 q891)
   have q894 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q888 q84 q889 q77 (@RankCircuits.Cash.Proof.ajs ℝ q5 q886 q179) q893
   have q895 := @RankCircuits.Cash.L.weaken ℝ _ q75 1 3 rfl (RankCircuits.Cash.L.refute _ _ q188)
   have q896 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q885 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q897 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q898 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q897 q134
   have q899 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q898 q896 q134
   have q901 := fun (q883 : RankCircuits.Cash.L.D q887 3) => RankCircuits.Cash.L.orClash _ _ _ _ q894 q895 (RankCircuits.Cash.L.negD _ _ _ q899 q883)
   have q902 := @RankCircuits.Cash.L.unpackD ℝ q5 q887 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q901)
   have q903 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559999999999808, 0⟩) (⟨0, 2559999999999808, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q885) rfl
   have q904 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559999999999808, 0⟩) (⟨0, 2559999999999808, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2559999999999808, 0⟩) (⟨2559999999999808, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   let q906 := RankCircuits.Cash.Proof.leaf ⟨0, 2559999999999808, 0⟩ q174
   let q907 := RankCircuits.Cash.Proof.leaf ⟨2559999999999808, 0, 0⟩ q884
   have q908 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q904 q905 (@RankCircuits.Cash.Proof.aj ℝ q5 q906 q907)
   let q909 := RankCircuits.Cash.Proof.leaf ⟨0, 2559999999999808, 0⟩ q885
   have q910 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q906 q907) q909
   have q911 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q908 q903 q910
   have q912 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨8719999999999364, 0, 0⟩) (⟨0, 2559999999999808, 0⟩) (⟨6159999999999556, 0, 0⟩) rfl
   let q913 := RankCircuits.Cash.Proof.leaf ⟨6159999999999556, 0, 0⟩ q174
   have q914 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q912 (@RankCircuits.Cash.Proof.aj ℝ q5 q913 q871)
   let q915 := RankCircuits.Cash.Proof.node q913 q871
   have q916 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q914 (@RankCircuits.Cash.Proof.aj ℝ q5 q915 q907)
   let q917 := RankCircuits.Cash.Proof.node q915 q907
   have q918 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q916 (@RankCircuits.Cash.Proof.aj ℝ q5 q917 q909)
   have q919 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q917 q909) q879
   have q920 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q918 q919
   have q921 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q882 (RankCircuits.Cash.Proof.heqMul _ _ _ q902 q911) q920
   have q922 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
   have q923 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q924 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q925 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q174) q886 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q174) RankCircuits.Cash.Proof.z q886 q924 (@RankCircuits.Cash.Proof.azl ℝ q5 q886)
   have q926 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q84 q888 q81 q923 q925
   have q927 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q924 q896 q134
   have q928 := RankCircuits.Cash.L.negD _ _ 4 q927 (RankCircuits.Cash.L.packD _ _ q926)
   have q929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q930 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q885) rfl
   let q931 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q885
   have q932 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q929 q930 (@RankCircuits.Cash.Proof.aj ℝ q5 q179 q931)
   have q933 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q932 q928
   have q934 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q179 q931) RankCircuits.Cash.Proof.Kind.eq q933
   have q935 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5119999999999616, 0⟩) (⟨0, 5119999999999616, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q936 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5119999999999616, 0⟩) (⟨2559999999999808, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q885) rfl
   have q937 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 5119999999999616, 0⟩ q174) (RankCircuits.Cash.Proof.leaf ⟨2559999999999808, 0, 0⟩ q885)
   have q938 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q935 q936 q937
   have q939 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q885 (⟨0, 2559999999999808, 0⟩) (⟨2559999999999808, 0, 0⟩) rfl
   have q940 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨6159999999999556, 0, 0⟩) (⟨0, 5119999999999616, 0⟩) (⟨1039999999999940, 0, 0⟩) rfl
   let q941 := RankCircuits.Cash.Proof.leaf ⟨1039999999999940, 0, 0⟩ q174
   have q942 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q940 (@RankCircuits.Cash.Proof.aj ℝ q5 q941 q871)
   let q943 := RankCircuits.Cash.Proof.node q941 q871
   have q944 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q942 (@RankCircuits.Cash.Proof.aj ℝ q5 q943 q907)
   let q945 := RankCircuits.Cash.Proof.node q943 q907
   have q946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q944 q939 (@RankCircuits.Cash.Proof.azr ℝ q5 q945)
   have q947 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q917 q909) q879 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 5119999999999616, 0⟩ q174) (RankCircuits.Cash.Proof.leaf
     ⟨2559999999999808, 0, 0⟩ q885)) q945 (RankCircuits.Cash.Proof.node q945 q879) q946 (@RankCircuits.Cash.Proof.aj ℝ q5 q945 q879)
   have q948 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q921 (RankCircuits.Cash.Proof.heqMul _ _ _ q934 q938) q947
   have q949 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q803 (⟨0, 1279999999999936, 0⟩) (⟨1279999999999936, 0, 0⟩) rfl
   have q950 := @RankCircuits.Cash.Proof.right1 ℝ _ q941 q871 q814 RankCircuits.Cash.Proof.z q941 q949 (@RankCircuits.Cash.Proof.azr ℝ q5 q941)
   let q951 := RankCircuits.Cash.Proof.node q941 q907
   have q952 := @RankCircuits.Cash.Proof.right0 ℝ _ q943 q907 q814 q941 q951 q950 (@RankCircuits.Cash.Proof.aj ℝ q5 q941 q907)
   have q953 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q952 (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q951)
   let q954 := RankCircuits.Cash.Proof.node q833 q951
   have q955 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q953 (@RankCircuits.Cash.Proof.aj ℝ q5 q954 q799)
   let q956 := RankCircuits.Cash.Proof.node q873 q830
   have q957 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q830 q873) (@RankCircuits.Cash.Proof.aj ℝ q5 q956 q846)
   have q958 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q954 q799) (RankCircuits.Cash.Proof.node q956 q846)
   have q959 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q955 q957 q958
   have q960 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q839 q948 q959
   let q961 := RankCircuits.Cash.Proof.node q777 q954
   let q962 := RankCircuits.Cash.Proof.node q799 q772
   have q963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q777 q954) (@RankCircuits.Cash.Proof.ajs ℝ q5 q772 q799) (@RankCircuits.Cash.Proof.aj ℝ q5 q961 q962)
   let q964 := RankCircuits.Cash.Proof.node q961 q962
   have q965 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q963 (@RankCircuits.Cash.Proof.aj ℝ q5 q964 q780)
   let q966 := RankCircuits.Cash.Proof.node q846 q718
   have q967 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q718 q846) (@RankCircuits.Cash.Proof.aj ℝ q5 q782 q966)
   let q968 := RankCircuits.Cash.Proof.node q782 q966
   have q969 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q967 (@RankCircuits.Cash.Proof.aj ℝ q5 q956 q968)
   have q970 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q964 q780) (RankCircuits.Cash.Proof.node q956 q968)
   have q971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q965 q969 q970
   have q972 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q785 q960 q971
   let q974 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 97 RankCircuits.Cash.Proof.eps)
   let q975 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q974) 1 RankCircuits.Cash.Proof.eps
   let q976 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q975
   let q977 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 96 RankCircuits.Cash.Proof.eps)
   let q978 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q977) 1 RankCircuits.Cash.Proof.eps
   let q979 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)
   let q980 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q979) 1 RankCircuits.Cash.Proof.eps
   let q981 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q980
   let q982 := RankCircuits.Cash.Proof.node q976 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q978) q981)
   have q983 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q977
   have q984 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q979
   have q985 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q974
   have q986 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 96 1 q31) rfl
   let q987 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q978
   let q988 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q980
   have q989 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q978 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q990 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q980 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q991 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q989 q990 q134
   have q992 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q991 (@RankCircuits.Cash.Proof.azr ℝ q5 q976)
   have q993 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q983 q984 q985 q986 (@RankCircuits.Cash.Proof.aj ℝ q5 q987 q988) q992
   have q995 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 97 97 q31) rfl
   let q997 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 194 RankCircuits.Cash.Proof.eps)
   have q998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 194 1 q31) rfl
   let q1000 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 195 RankCircuits.Cash.Proof.eps)
   have q1001 := RankCircuits.Cash.Proof.preB p.L _ _ _ 195 195 q31
   have q1002 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1001 rfl
   let q1004 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 390 RankCircuits.Cash.Proof.eps)
   have q1005 := RankCircuits.Cash.Proof.preB p.L _ _ _ 390 390 q31
   have q1006 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1005 rfl
   have q1007 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1002)
   let q1009 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 780 RankCircuits.Cash.Proof.eps)
   have q1010 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 780 1 q31) rfl
   let q1012 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 781 RankCircuits.Cash.Proof.eps)
   have q1013 := RankCircuits.Cash.Proof.preB p.L _ _ _ 781 781 q31
   have q1014 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1013 rfl
   let q1016 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1562 RankCircuits.Cash.Proof.eps)
   have q1017 := RankCircuits.Cash.Proof.preB p.L _ _ _ 1562 1562 q31
   have q1018 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1017 rfl
   have q1019 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1014)
   let q1021 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3124 RankCircuits.Cash.Proof.eps)
   have q1022 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3124 1 q31
   have q1023 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1022 rfl
   let q1025 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3125 RankCircuits.Cash.Proof.eps)
   have q1026 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3125 3125 q31
   have q1027 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1026 rfl
   let q1029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6250 RankCircuits.Cash.Proof.eps)
   have q1030 := RankCircuits.Cash.Proof.preB p.L _ _ _ 6250 6250 q31
   have q1031 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1030 rfl
   have q1032 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1027)
   have q1034 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1031)
   have q1036 := RankCircuits.Cash.Proof.preB p.L _ _ _ 25000 25000 q31
   have q1037 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1036 rfl
   have q1038 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q745)
   let q1040 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 50000 RankCircuits.Cash.Proof.eps)
   have q1041 := RankCircuits.Cash.Proof.preB p.L _ _ _ 50000 50000 q31
   have q1042 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1041 rfl
   have q1043 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1037)
   let q1045 := p.L ^ 100000
   have q1046 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q1045)
   let q1048 := q1045⁻¹
   let q1049 := RankCircuits.Cash.Proof.pre q1048 1 RankCircuits.Cash.Proof.eps
   have q1050 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1049 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1051 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q1048) q1050
   have q1052 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1049)
   have q1053 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q1051 q1052
   let q1056 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1049
   have q1057 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L)
   have q1058 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 1 1 q31) rfl
   have q1059 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1057 q1058
   have q1060 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 2 1 q31) rfl
   have q1061 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1059 (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q1060
   have q1062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 3 3 q31) rfl
   have q1063 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1061 q1062
   have q1064 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 6 6 q31) rfl
   have q1065 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1063 q1064
   have q1066 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 12 12 q31) rfl
   have q1067 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1065 q1066
   have q1068 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 24 24 q31) rfl
   have q1069 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1067 q1068
   have q1070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 48 48 q31) rfl
   have q1071 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1069 q1070
   have q1072 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1071 (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q986
   have q1073 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1072 q995
   have q1074 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1073 (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q998
   have q1075 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1074 q1002
   have q1076 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1075 q1006
   have q1077 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1076 (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q1010
   have q1078 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1077 q1014
   have q1079 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1078 q1018
   have q1080 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1079 (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q1023
   have q1081 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1080 q1027
   have q1082 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1081 q1031
   have q1083 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1082 q745
   have q1084 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1083 q1037
   have q1085 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1084 q1042
   have q1086 := RankCircuits.Cash.Proof.invOther _ _ _ _ q1085 q1085 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q1048)
   have q1087 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q1045⁻¹)
   have q1088 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q1049) (@Eq.refl Bool true)
   have q1089 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q1048 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1056 q1056 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q1048) q1088
   have q1090 := @Eq.trans ℝ (1 / q1045) (1 * q1048) q1056 (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q1045) q1089
   let q1091 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q1092 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1091 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1093 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q1092
   have q1094 := @RankCircuits.Cash.Proof.aj ℝ q5 q1056 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1091)
   have q1095 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1090 q1093 q1094
   have q1096 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1095 (And.right (Stage.s_rule p))
   have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1091 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1098 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1050 q1097 q134
   have q1099 := RankCircuits.Cash.L.negD _ _ 5 q1098 (RankCircuits.Cash.L.packD _ _ q1096)
   let q1100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1091
   have q1101 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1100
   have q1102 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1049 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1103 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1049) q1100 q1056 RankCircuits.Cash.Proof.z q1100 q1102 (@RankCircuits.Cash.Proof.azl ℝ q5 q1100)
   let q1104 := RankCircuits.Cash.Proof.pre (Real.log q1045⁻¹) 1 RankCircuits.Cash.Proof.eps
   have q1105 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1106 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1100) 1 RankCircuits.Cash.Proof.eps
   let q1107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1106
   have q1108 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1105 (@RankCircuits.Cash.Proof.azl ℝ q5 q1107)
   have q1109 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1110 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1104
   let q1112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1106
   have q1113 := @RankCircuits.Cash.Proof.both ℝ _ q1111 q1112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1104) q1107 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1109 q1110 q134
   let q1114 := RankCircuits.Cash.Proof.node q1111 q1112
   have q1115 := RankCircuits.Cash.L.negD _ _ _ q1113 (@RankCircuits.Cash.L.topD ℝ q5 q1114)
   have q1117 := fun (q1055 : RankCircuits.Cash.L.D q1056 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1101 (RankCircuits.Cash.L.linkGiven _ _ _ q1086 q1087) q1103 q1108 1 _ 6 7
     (RankCircuits.Cash.L.packD _ _ q328) q1055 q1099 q1115 (@Eq.refl Bool true)
   have q1118 := RankCircuits.Cash.L.negD _ _ _ q1050 (RankCircuits.Cash.L.refute _ _ q1117)
   have q1120 := fun (q1047 : q1048 ≤ 0) => have q1054 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1053 q1047 :); have q1119 := (RankCircuits.Cash.L.intersect _ 5 2
     (RankCircuits.Cash.L.packD _ _ q1054) q1118 :); (RankCircuits.Cash.L.botD _ q1119 :)
   have q1122 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q134
   have q1123 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps))
   have q1124 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1085 q1122 q1123
   have q1128 := fun (q1044 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps)) 6) => have q1127 := (fun (q1121 : 0 < q1045) =>
     have q1125 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1124 q1121 :); have q1126 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q1125) q1044 :);
     (RankCircuits.Cash.L.botD _ q1126 :) :); (Or.elim (And.left q1046) q1120 q1127 :)
   have q1130 := fun (q1039 : RankCircuits.Cash.L.D q1040 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1042 _ 5 _ q1039 q1043 (RankCircuits.Cash.L.refute _ _ q1128) rfl
   have q1132 := fun (q1035 : RankCircuits.Cash.L.D q742 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1037 _ 5 _ q1035 q1038 (RankCircuits.Cash.L.refute _ _ q1130) rfl
   have q1134 := fun (q1033 : RankCircuits.Cash.L.D q740 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q745 _ 5 _ q1033 q1034 (RankCircuits.Cash.L.refute _ _ q1132) rfl
   have q1136 := fun (q1028 : RankCircuits.Cash.L.D q1029 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1031 _ 5 _ q1028 q1032 (RankCircuits.Cash.L.refute _ _ q1134) rfl
   have q1138 := fun (q1024 : RankCircuits.Cash.L.D q1025 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1027 _ _ _ q1024 (@RankCircuits.Cash.L.topD ℝ q5 q1025) (RankCircuits.Cash.L.refute _ _ q1136) rfl
   have q1140 := fun (q1020 : RankCircuits.Cash.L.D q1021 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1023 _ _ _ q1020 (@RankCircuits.Cash.L.topD ℝ q5 q979) (RankCircuits.Cash.L.refute _ _ q1138) rfl
   have q1141 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1018)
   have q1142 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1140) q1141
   have q1144 := fun (q1015 : RankCircuits.Cash.L.D q1016 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1018 _ 5 _ q1015 q1019 q1142 rfl
   have q1146 := fun (q1011 : RankCircuits.Cash.L.D q1012 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1014 _ _ _ q1011 (@RankCircuits.Cash.L.topD ℝ q5 q1012) (RankCircuits.Cash.L.refute _ _ q1144) rfl
   have q1148 := fun (q1008 : RankCircuits.Cash.L.D q1009 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1010 _ _ _ q1008 (@RankCircuits.Cash.L.topD ℝ q5 q979) (RankCircuits.Cash.L.refute _ _ q1146) rfl
   have q1149 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1006)
   have q1150 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1148) q1149
   have q1152 := fun (q1003 : RankCircuits.Cash.L.D q1004 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1006 _ 5 _ q1003 q1007 q1150 rfl
   have q1154 := fun (q999 : RankCircuits.Cash.L.D q1000 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1002 _ _ _ q999 (@RankCircuits.Cash.L.topD ℝ q5 q1000) (RankCircuits.Cash.L.refute _ _ q1152) rfl
   have q1156 := fun (q996 : RankCircuits.Cash.L.D q997 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q998 _ _ _ q996 (@RankCircuits.Cash.L.topD ℝ q5 q979) (RankCircuits.Cash.L.refute _ _ q1154) rfl
   have q1157 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q995)
   have q1158 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1156) q1157
   have q1160 := fun (q994 : RankCircuits.Cash.L.D q974 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q995 _ _ _ q994 (@RankCircuits.Cash.L.topD ℝ q5 q974) q1158 rfl
   have q1162 := fun (q973 : RankCircuits.Cash.L.D q982 3) => RankCircuits.Cash.L.orClash _ _ _ _ q993 (RankCircuits.Cash.L.refute _ _ q1160) q973
   have q1163 := @RankCircuits.Cash.L.unpackD ℝ q5 q982 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1162)
   have q1164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q975) (@Eq.refl Bool true)
   have q1165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q978) rfl
   have q1166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q1167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1165 q1166 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1168 := RankCircuits.Cash.Proof.leaf ⟨20480000, 0, 0⟩ q975
   let q1169 := RankCircuits.Cash.Proof.leaf ⟨0, 20480000, 0⟩ q978
   let q1170 := RankCircuits.Cash.Proof.node q1169 (RankCircuits.Cash.Proof.leaf ⟨0, 20480000, 0⟩ q980)
   have q1171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1164 q1167 (@RankCircuits.Cash.Proof.aj ℝ q5 q1168 q1170)
   have q1172 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q284
   let q1173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q284) 1 RankCircuits.Cash.Proof.eps
   have q1174 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1173 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1175 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1173 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1176 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q788)
   have q1177 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1175 q1176
   have q1178 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1172 q786 q282 q1174 q1177
   have q1179 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1178)
   have q1180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q788) rfl
   have q1181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1173) (@Eq.refl Bool true)
   let q1182 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q788
   let q1183 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1173
   have q1184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1180 q1181 (@RankCircuits.Cash.Proof.aj ℝ q5 q1182 q1183)
   have q1185 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q264
   have q1186 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q260
   let q1187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q264) 1 RankCircuits.Cash.Proof.eps
   have q1188 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1187 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1189 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1187 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1190 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q260) 1 RankCircuits.Cash.Proof.eps
   let q1191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1190
   have q1192 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1189 (@RankCircuits.Cash.Proof.azl ℝ q5 q1191)
   have q1193 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1185 q1186 q262 q1188 q1192
   have q1194 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1189 q1194 q134
   have q1196 := RankCircuits.Cash.L.negD _ _ 4 q1195 (RankCircuits.Cash.L.packD _ _ q1193)
   have q1197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1187) (@Eq.refl Bool true)
   have q1198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1190) rfl
   let q1199 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1187
   let q1200 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1190
   have q1201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1197 q1198 (@RankCircuits.Cash.Proof.aj ℝ q5 q1199 q1200)
   have q1202 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q1201 q1196
   have q1203 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1199 q1200) RankCircuits.Cash.Proof.Kind.eq q1202
   have q1204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1187) rfl
   have q1205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1190) rfl
   let q1206 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1187
   have q1207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1204 q1205 (@RankCircuits.Cash.Proof.aj ℝ q5 q1206 q1191)
   have q1208 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1179 q1184) (RankCircuits.Cash.Proof.heqMul _ _ _ q1203 q1207) (@RankCircuits.Cash.Proof.right0 ℝ _ q1206 q1191 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1182 q1183 q1206 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1182 q1206) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1183)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1191))
   have q1209 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1163 q1171) q1208 (@RankCircuits.Cash.Proof.both ℝ _ q1168 q1170 _ q1191 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1183 q1168 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1168 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1183)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1170 q1191) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q326) 1 RankCircuits.Cash.Proof.eps
   let q1212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1211
   let q1213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q476) 1 RankCircuits.Cash.Proof.eps
   let q1214 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1212 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1213)) q1107
   have q1215 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q326
   have q1216 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q476
   have q1217 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1211 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1213
   have q1219 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1217 (@RankCircuits.Cash.Proof.azl ℝ q5 q1218)
   have q1220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1219 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q1218)
   have q1221 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1215 q1101 q1216 q372 (@RankCircuits.Cash.Proof.aj ℝ q5 q1212 q1107) q1220
   have q1222 := @RankCircuits.Cash.L.weaken ℝ _ q476 1 3 rfl (RankCircuits.Cash.L.refute _ _ q478)
   have q1223 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1224 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1226 := @RankCircuits.Cash.Proof.both ℝ _ q1212 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1213) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1211) q1218 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1224 q1225 q134
   have q1227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1226 q1223 q134
   have q1229 := fun (q1210 : RankCircuits.Cash.L.D q1214 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1221 q1222 (RankCircuits.Cash.L.negD _ _ _ q1227 q1210)
   have q1230 := @RankCircuits.Cash.L.unpackD ℝ q5 q1214 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1229)
   have q1231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q1232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1211) (@Eq.refl Bool true)
   have q1233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1213) rfl
   let q1234 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q1211
   let q1235 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 0⟩ q1213
   have q1236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1232 q1233 (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1235)
   let q1237 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q1106
   have q1238 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1234 q1235) q1237
   have q1239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1236 q1231 q1238
   have q1240 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q288
   let q1241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q288) 1 RankCircuits.Cash.Proof.eps
   have q1242 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1243 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1244 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1173)
   have q1245 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1243 q1244
   have q1246 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1240 q1172 q286 q1242 q1245
   have q1247 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1246)
   have q1248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1173) rfl
   have q1249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1241) (@Eq.refl Bool true)
   let q1250 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1173
   let q1251 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1241
   have q1252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1248 q1249 (@RankCircuits.Cash.Proof.aj ℝ q5 q1250 q1251)
   let q1253 := RankCircuits.Cash.Proof.node q1235 q1250
   have q1254 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1235 q1250) (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1253)
   let q1255 := RankCircuits.Cash.Proof.node q1234 q1253
   have q1256 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1254 (@RankCircuits.Cash.Proof.aj ℝ q5 q1255 q1251)
   have q1257 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1255 q1251) q1237
   have q1258 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1256 q1257
   have q1259 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1230 q1239) (RankCircuits.Cash.Proof.heqMul _ _ _ q1247 q1252) q1258
   have q1260 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q458
   have q1261 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q456
   let q1262 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q458) 1 RankCircuits.Cash.Proof.eps
   have q1263 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1262 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1264 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1262 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1265 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q456) 1 RankCircuits.Cash.Proof.eps
   let q1266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1265
   have q1267 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1264 (@RankCircuits.Cash.Proof.azr ℝ q5 q1266)
   have q1268 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1260 q1261 q394 q1263 q1267
   have q1269 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1268)
   have q1270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1265) (@Eq.refl Bool true)
   have q1271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1262) (@Eq.refl Bool true)
   let q1272 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1265
   let q1273 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1262
   have q1274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1270 q1271 (@RankCircuits.Cash.Proof.aj ℝ q5 q1272 q1273)
   have q1275 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q47
   have q1276 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q43
   let q1277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
   have q1278 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1277 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1279 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1277 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
   let q1281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1280
   have q1282 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1279 (@RankCircuits.Cash.Proof.azr ℝ q5 q1281)
   have q1283 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1275 q1276 q45 q1278 q1282
   have q1284 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1283)
   have q1285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79999999999996, 0, 0⟩) (⟨79999999999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1280) (@Eq.refl Bool true)
   have q1286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79999999999996, 0, 0⟩) (⟨0, 159999999999992, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1277) (@Eq.refl Bool true)
   let q1287 := RankCircuits.Cash.Proof.leaf ⟨79999999999996, 0, 0⟩ q1280
   let q1288 := RankCircuits.Cash.Proof.leaf ⟨0, 159999999999992, 0⟩ q1277
   have q1289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1285 q1286 (@RankCircuits.Cash.Proof.aj ℝ q5 q1287 q1288)
   let q1291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q761
   let q1292 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q670) 1 RankCircuits.Cash.Proof.eps
   let q1293 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1291 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1292)) q236
   have q1294 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q670
   let q1295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1292
   have q1296 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1292 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1297 := @RankCircuits.Cash.Proof.left1 ℝ _ q1291 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1292) q1295 RankCircuits.Cash.Proof.z q1291 q1296 (@RankCircuits.Cash.Proof.azr ℝ q5 q1291)
   have q1298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1297 q232 (@RankCircuits.Cash.Proof.azr ℝ q5 q1291)
   have q1299 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1294 q29 q759 q668 (@RankCircuits.Cash.Proof.aj ℝ q5 q1295 q641) q1298
   have q1300 := @RankCircuits.Cash.L.weaken ℝ _ q667 1 3 rfl (RankCircuits.Cash.L.refute _ _ q695)
   have q1302 := fun (q1290 : RankCircuits.Cash.L.D q1293 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1299 q1300 q1290
   have q1303 := @RankCircuits.Cash.L.unpackD ℝ q5 q1293 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1302)
   have q1304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   have q1305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q761) rfl
   have q1306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1292) (@Eq.refl Bool true)
   let q1307 := RankCircuits.Cash.Proof.leaf ⟨1024000000000, 0, 0⟩ q761
   let q1308 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000000000, 0⟩ q1292
   have q1309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1305 q1306 (@RankCircuits.Cash.Proof.aj ℝ q5 q1307 q1308)
   let q1310 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000000000, 0⟩ q231
   have q1311 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1307 q1308) q1310
   have q1312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1309 q1304 q1311
   have q1313 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1284 q1289) (RankCircuits.Cash.Proof.heqMul _ _ _ q1303 q1312) (@RankCircuits.Cash.Proof.both ℝ _ q1287 q1288 _ q1310 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1307 q1308 q1287 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1287 q1307) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1308)) (@RankCircuits.Cash.Proof.aj ℝ _ q1288 q1310) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1314 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1269 q1274) q1313 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q1272 q1273 _ q1308 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1272 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q1273 q1308) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1315 := RankCircuits.Cash.Proof.node q1272 (RankCircuits.Cash.Proof.node q1287 q1307)
   let q1316 := RankCircuits.Cash.Proof.node q1253 q1315
   have q1317 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1253 q1315) (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1316)
   let q1318 := RankCircuits.Cash.Proof.node q1273 q1251
   have q1319 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1251 q1273) (@RankCircuits.Cash.Proof.aj ℝ q5 q1308 q1318)
   let q1320 := RankCircuits.Cash.Proof.node q1234 q1316
   let q1321 := RankCircuits.Cash.Proof.node q1308 q1318
   have q1322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1317 q1319 (@RankCircuits.Cash.Proof.aj ℝ q5 q1320 q1321)
   let q1323 := RankCircuits.Cash.Proof.node q1288 q1237
   have q1324 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1237 q1288) (@RankCircuits.Cash.Proof.aj ℝ q5 q1323 q1310)
   have q1325 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1320 q1321) (RankCircuits.Cash.Proof.node q1323 q1310)
   have q1326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1322 q1324 q1325
   have q1327 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1259 q1314 q1326
   have q1328 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1173 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have q1329 := @RankCircuits.Cash.Proof.right1 ℝ _ q1235 q1250 q1183 RankCircuits.Cash.Proof.z q1235 q1328 (@RankCircuits.Cash.Proof.azr ℝ q5 q1235)
   let q1330 := RankCircuits.Cash.Proof.node q1235 q1315
   have q1331 := @RankCircuits.Cash.Proof.right0 ℝ _ q1253 q1315 q1183 q1235 q1330 q1329 (@RankCircuits.Cash.Proof.aj ℝ q5 q1235 q1315)
   let q1332 := RankCircuits.Cash.Proof.node q1182 q1206
   let q1333 := RankCircuits.Cash.Proof.node q1168 q1332
   have q1334 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1331 (@RankCircuits.Cash.Proof.aj ℝ q5 q1333 q1330)
   let q1335 := RankCircuits.Cash.Proof.node q1333 q1330
   have q1336 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1334 (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1335)
   let q1337 := RankCircuits.Cash.Proof.node q1234 q1335
   have q1338 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1336 (@RankCircuits.Cash.Proof.aj ℝ q5 q1337 q1321)
   let q1339 := RankCircuits.Cash.Proof.node q1288 q1191
   have q1340 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1191 q1288) (@RankCircuits.Cash.Proof.aj ℝ q5 q1339 q1237)
   let q1341 := RankCircuits.Cash.Proof.node q1339 q1237
   let q1342 := RankCircuits.Cash.Proof.node q1170 q1310
   have q1343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1340 (@RankCircuits.Cash.Proof.aj ℝ q5 q1170 q1310) (@RankCircuits.Cash.Proof.aj ℝ q5 q1341 q1342)
   have q1344 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1337 q1321) (RankCircuits.Cash.Proof.node q1341 q1342)
   have q1345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1338 q1343 q1344
   have q1346 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1209 q1327 q1345
   let q1348 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q661) 1 RankCircuits.Cash.Proof.eps
   let q1349 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q765 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1348)) q641
   have q1350 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q661
   have q1351 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q764 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1348
   have q1353 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1351 (@RankCircuits.Cash.Proof.azl ℝ q5 q1352)
   have q1354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1353 q232 (@RankCircuits.Cash.Proof.azr ℝ q5 q1352)
   have q1355 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q760 q29 q1350 q662 (@RankCircuits.Cash.Proof.aj ℝ q5 q765 q641) q1354
   have q1356 := @RankCircuits.Cash.L.weaken ℝ _ q661 1 3 rfl (RankCircuits.Cash.L.refute _ _ q699)
   have q1357 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1358 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q764 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1359 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1348 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1360 := @RankCircuits.Cash.Proof.both ℝ _ q765 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1348) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q764) q1352 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1358 q1359 q134
   have q1361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1360 q1357 q134
   have q1363 := fun (q1347 : RankCircuits.Cash.L.D q1349 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1355 q1356 (RankCircuits.Cash.L.negD _ _ _ q1361 q1347)
   have q1364 := @RankCircuits.Cash.L.unpackD ℝ q5 q1349 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1363)
   have q1365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512000000000, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   have q1366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512000000000, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q764) rfl
   have q1367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512000000000, 0⟩) (⟨512000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1348) rfl
   let q1368 := RankCircuits.Cash.Proof.leaf ⟨0, 512000000000, 0⟩ q764
   let q1369 := RankCircuits.Cash.Proof.leaf ⟨512000000000, 0, 0⟩ q1348
   have q1370 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1366 q1367 (@RankCircuits.Cash.Proof.aj ℝ q5 q1368 q1369)
   let q1371 := RankCircuits.Cash.Proof.leaf ⟨0, 512000000000, 0⟩ q231
   have q1372 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1368 q1369) q1371
   have q1373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1370 q1365 q1372
   have q1374 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q317
   have q1375 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q314
   let q1376 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q317) 1 RankCircuits.Cash.Proof.eps
   have q1377 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1376 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1378 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1376 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1379 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q314) 1 RankCircuits.Cash.Proof.eps
   let q1380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1379
   have q1381 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1378 (@RankCircuits.Cash.Proof.azr ℝ q5 q1380)
   have q1382 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1374 q1375 q315 q1377 q1381
   have q1383 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1382)
   have q1384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1379) (@Eq.refl Bool true)
   have q1385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1376) (@Eq.refl Bool true)
   let q1386 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q1379
   let q1387 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q1376
   have q1388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1384 q1385 (@RankCircuits.Cash.Proof.aj ℝ q5 q1386 q1387)
   have q1389 := RankCircuits.Cash.Proof.preB q21 _ _ _ 625 625 q31
   have q1390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1389 rfl
   have q1391 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q632 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1392 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 1250 RankCircuits.Cash.Proof.eps)
   have q1393 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1392
   have q1394 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q632 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1395 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1392) 1 RankCircuits.Cash.Proof.eps
   let q1396 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1395
   have q1397 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1394 (@RankCircuits.Cash.Proof.azl ℝ q5 q1396)
   have q1398 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q638 q1393 q1390 q1391 q1397
   have q1399 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1395 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1394 q1399 q134
   have q1401 := RankCircuits.Cash.L.negD _ _ 4 q1400 (RankCircuits.Cash.L.packD _ _ q1398)
   have q1402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q632) rfl
   have q1403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   let q1404 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1395
   have q1405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1402 q1403 (@RankCircuits.Cash.Proof.aj ℝ q5 q633 q1404)
   have q1406 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q1405 q1401
   have q1407 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q633 q1404) RankCircuits.Cash.Proof.Kind.eq q1406
   have q1408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32000000000, 0⟩) (⟨0, 32000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q632) rfl
   have q1409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32000000000, 0⟩) (⟨16000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   let q1410 := RankCircuits.Cash.Proof.leaf ⟨0, 32000000000, 0⟩ q632
   let q1411 := RankCircuits.Cash.Proof.leaf ⟨16000000000, 0, 0⟩ q1395
   have q1412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1408 q1409 (@RankCircuits.Cash.Proof.aj ℝ q5 q1410 q1411)
   have q1413 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1383 q1388) (RankCircuits.Cash.Proof.heqMul _ _ _ q1407 q1412) (@RankCircuits.Cash.Proof.left0 ℝ _ q1386 q1387 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1410 q1411 q1386 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1386 q1411) (@RankCircuits.Cash.Proof.aj ℝ _ q1410 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1387))
   have q1414 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1364 q1373) q1413 (@RankCircuits.Cash.Proof.both ℝ _ _ q1371 _ q1387 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q1368 q1369 q1410 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1368 q1410) (@RankCircuits.Cash.Proof.aj ℝ _ q1369 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1371 q1387)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)
   let q1417 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1416) 1 RankCircuits.Cash.Proof.eps
   let q1418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)
   let q1419 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1418) 1 RankCircuits.Cash.Proof.eps
   let q1420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1419
   let q1421 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1417)) q1420
   have q1422 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1418
   have q1423 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1416
   have q1424 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q31
   have q1425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1424 rfl
   have q1426 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1419 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1417
   have q1428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azl ℝ q5 q1427)
   have q1429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1428 q1426 (@RankCircuits.Cash.Proof.azr ℝ q5 q1427)
   have q1430 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1422 q84 q1423 q1425 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1420 q179) q1429
   have q1433 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q31
   have q1434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1433 rfl
   let q1436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)
   have q1437 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q31
   have q1438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1437 rfl
   have q1440 := fun (q1435 : RankCircuits.Cash.L.D q1436 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1438 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q1435 rfl
   have q1442 := fun (q1432 : RankCircuits.Cash.L.D q1418 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1434 _ _ _ (RankCircuits.Cash.L.refute _ _ q1440) (RankCircuits.Cash.L.refute _ _ q1440) q1432 rfl
   have q1444 := fun (q1431 : RankCircuits.Cash.L.D q1416 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1425 _ _ _ (RankCircuits.Cash.L.refute _ _ q1442) (RankCircuits.Cash.L.refute _ _ q184) q1431 rfl
   have q1445 := @RankCircuits.Cash.L.weaken ℝ _ q1416 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1444)
   have q1446 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1419 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1447 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1448 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q1447 q134
   have q1449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1448 q1446 q134
   have q1451 := fun (q1415 : RankCircuits.Cash.L.D q1421 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1430 q1445 (RankCircuits.Cash.L.negD _ _ _ q1449 q1415)
   have q1452 := @RankCircuits.Cash.L.unpackD ℝ q5 q1421 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1451)
   have q1453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1419) rfl
   have q1454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q1455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1417) rfl
   let q1456 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q174
   let q1457 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1417
   have q1458 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1454 q1455 (@RankCircuits.Cash.Proof.aj ℝ q5 q1456 q1457)
   let q1459 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1419
   have q1460 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1456 q1457) q1459
   have q1461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1458 q1453 q1460
   have q1462 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q272
   have q1463 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q268
   let q1464 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q272) 1 RankCircuits.Cash.Proof.eps
   have q1465 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1464 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1466 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1464 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1467 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q268) 1 RankCircuits.Cash.Proof.eps
   have q1468 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1467)
   have q1469 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1466 q1468
   have q1470 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1462 q1463 q270 q1465 q1469
   have q1471 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1470)
   have q1472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1467) (@Eq.refl Bool true)
   have q1473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1464) (@Eq.refl Bool true)
   let q1474 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1467
   let q1475 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1464
   have q1476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1472 q1473 (@RankCircuits.Cash.Proof.aj ℝ q5 q1474 q1475)
   have q1477 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1452 q1461) (RankCircuits.Cash.Proof.heqMul _ _ _ q1471 q1476) (@RankCircuits.Cash.Proof.both ℝ _ _ q1459 q1474 q1475 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1456 q1457 q1474 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1457 q1474) (@RankCircuits.Cash.Proof.aj ℝ _ q1456 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1459 q1475) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1478 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q421))
   have q1479 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q421)
   let q1480 := RankCircuits.Cash.Proof.pre (Real.log q421) 1 RankCircuits.Cash.Proof.eps
   have q1481 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1480 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1482 := RankCircuits.Cash.Proof.normNeg _ _ _ q1479 q1481
   have q1483 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q536
   let q1484 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1480
   let q1485 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q531
   have q1486 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1482 q1483 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1484 q1485)
   have q1487 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1486 q1478
   have q1488 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1489 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1480
   have q1490 := @RankCircuits.Cash.Proof.both ℝ _ q1485 q1484 q539 q1489 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q532 q1488 q134
   have q1491 := RankCircuits.Cash.L.negD _ _ 4 q1490 (RankCircuits.Cash.L.packD _ _ q1487)
   have q1492 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q539 q1489) RankCircuits.Cash.Proof.Kind.eq q1491
   let q1493 := RankCircuits.Cash.Proof.node q1457 q1474
   let q1494 := RankCircuits.Cash.Proof.node q1493 q539
   have q1495 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1493 q539) (@RankCircuits.Cash.Proof.aj ℝ q5 q1456 q1494)
   let q1496 := RankCircuits.Cash.Proof.node q1456 q1494
   have q1497 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1495 (@RankCircuits.Cash.Proof.aj ℝ q5 q1496 q1489)
   have q1498 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1496 q1489) (RankCircuits.Cash.Proof.node q1475 q1459)
   have q1499 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1497 q1498
   have q1500 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1477 q1492 q1499
   have q1501 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1040
   have q1502 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q1045)
   let q1503 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1040) 1 RankCircuits.Cash.Proof.eps
   have q1504 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1503 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1505 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1503 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1506 := RankCircuits.Cash.Proof.pre (Real.log q1045) 1 RankCircuits.Cash.Proof.eps
   let q1507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1506
   have q1508 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1505 (@RankCircuits.Cash.Proof.azr ℝ q5 q1507)
   have q1509 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1501 (RankCircuits.Cash.L.linkGiven _ _ _ q1085 q1502) q1042 q1504 q1508
   have q1510 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1509)
   have q1511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1506) (@Eq.refl Bool true)
   have q1512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20000, 0, 0⟩) (⟨0, 40000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1503) (@Eq.refl Bool true)
   let q1513 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q1506
   let q1514 := RankCircuits.Cash.Proof.leaf ⟨0, 40000, 0⟩ q1503
   have q1515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1511 q1512 (@RankCircuits.Cash.Proof.aj ℝ q5 q1513 q1514)
   let q1516 := RankCircuits.Cash.Proof.node q1494 q1513
   have q1517 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1494 q1513) (@RankCircuits.Cash.Proof.aj ℝ q5 q1456 q1516)
   let q1518 := RankCircuits.Cash.Proof.node q1456 q1516
   have q1519 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1517 (@RankCircuits.Cash.Proof.aj ℝ q5 q1518 q1489)
   let q1520 := RankCircuits.Cash.Proof.node q1514 q1459
   have q1521 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1459 q1514) (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q1520)
   have q1522 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1518 q1489) (RankCircuits.Cash.Proof.node q1475 q1520)
   have q1523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1519 q1521 q1522
   have q1524 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1500 (RankCircuits.Cash.Proof.heqMul _ _ _ q1510 q1515) q1523
   have q1525 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q305
   have q1526 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q302
   let q1527 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q305) 1 RankCircuits.Cash.Proof.eps
   have q1528 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1527 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1529 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1527 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1530 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q302) 1 RankCircuits.Cash.Proof.eps
   let q1531 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1530
   have q1532 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1529 (@RankCircuits.Cash.Proof.azr ℝ q5 q1531)
   have q1533 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1525 q1526 q303 q1528 q1532
   have q1534 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1533)
   have q1535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1530) (@Eq.refl Bool true)
   have q1536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1527) (@Eq.refl Bool true)
   let q1537 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1530
   let q1538 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q1527
   have q1539 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1535 q1536 (@RankCircuits.Cash.Proof.aj ℝ q5 q1537 q1538)
   have q1540 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))
   have q1541 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1542 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q980 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1543 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   let q1544 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1543
   have q1545 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1542 (@RankCircuits.Cash.Proof.azr ℝ q5 q1544)
   have q1546 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q984 q1540 q1058 q1541 q1545
   have q1547 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1546)
   have q1548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨655360000, 0, 0⟩) (⟨655360000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1543) (@Eq.refl Bool true)
   have q1549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨655360000, 0, 0⟩) (⟨0, 1310720000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   let q1550 := RankCircuits.Cash.Proof.leaf ⟨655360000, 0, 0⟩ q1543
   let q1551 := RankCircuits.Cash.Proof.leaf ⟨0, 1310720000, 0⟩ q980
   have q1552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1548 q1549 (@RankCircuits.Cash.Proof.aj ℝ q5 q1550 q1551)
   have q1553 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1534 q1539) (RankCircuits.Cash.Proof.heqMul _ _ _ q1547 q1552) (@RankCircuits.Cash.Proof.both ℝ _ q1537 q1538 q1550 q1551 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1537 q1550) (@RankCircuits.Cash.Proof.ajs ℝ _ q1538 q1551) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1554 := RankCircuits.Cash.Proof.node q1537 q1550
   let q1555 := RankCircuits.Cash.Proof.node q1516 q1554
   have q1556 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1516 q1554) (@RankCircuits.Cash.Proof.aj ℝ q5 q1456 q1555)
   let q1557 := RankCircuits.Cash.Proof.node q1456 q1555
   have q1558 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1556 (@RankCircuits.Cash.Proof.aj ℝ q5 q1557 q1489)
   let q1559 := RankCircuits.Cash.Proof.node q1551 q1520
   have q1560 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1520 q1551) (@RankCircuits.Cash.Proof.aj ℝ q5 q1559 q1538)
   let q1561 := RankCircuits.Cash.Proof.node q1559 q1538
   have q1562 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1560 (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q1561)
   have q1563 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1557 q1489) (RankCircuits.Cash.Proof.node q1475 q1561)
   have q1564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1558 q1562 q1563
   have q1565 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1524 q1553 q1564
   let q1566 := RankCircuits.Cash.Proof.node q1538 q1387
   have q1567 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1387 q1538) (@RankCircuits.Cash.Proof.aj ℝ q5 q1371 q1566)
   let q1568 := RankCircuits.Cash.Proof.node q1371 q1566
   have q1569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1567 (@RankCircuits.Cash.Proof.aj ℝ q5 q1559 q1568)
   let q1570 := RankCircuits.Cash.Proof.node q1559 q1568
   have q1571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1569 (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q1570)
   let q1572 := RankCircuits.Cash.Proof.node q1410 q1368
   let q1573 := RankCircuits.Cash.Proof.node q1369 (RankCircuits.Cash.Proof.node q1386 q1411)
   let q1574 := RankCircuits.Cash.Proof.node q1572 q1456
   let q1575 := RankCircuits.Cash.Proof.node q1573 q1555
   have q1576 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1572 q1456) (@RankCircuits.Cash.Proof.aj ℝ q5 q1573 q1555) (@RankCircuits.Cash.Proof.aj ℝ q5 q1574 q1575)
   let q1577 := RankCircuits.Cash.Proof.node q1574 q1575
   have q1578 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1576 (@RankCircuits.Cash.Proof.aj ℝ q5 q1577 q1489)
   have q1579 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1577 q1489) (RankCircuits.Cash.Proof.node q1475 q1570)
   have q1580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1578 q1571 q1579
   have q1581 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1414 q1565 q1580
   have q1582 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 20480000, 0⟩) (⟨0, 1310720000, 0⟩) (⟨0, 1331200000, 0⟩) rfl
   let q1583 := RankCircuits.Cash.Proof.leaf ⟨0, 1331200000, 0⟩ q980
   have q1584 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1582 (@RankCircuits.Cash.Proof.aj ℝ q5 q1169 q1583)
   let q1585 := RankCircuits.Cash.Proof.node q1169 q1583
   have q1586 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1584 (@RankCircuits.Cash.Proof.aj ℝ q5 q1585 q1520)
   have q1587 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 1024000000000, 0⟩) (⟨0, 512000000000, 0⟩) (⟨0, 1536000000000, 0⟩) rfl
   let q1588 := RankCircuits.Cash.Proof.leaf ⟨0, 1536000000000, 0⟩ q231
   have q1589 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1587 (@RankCircuits.Cash.Proof.aj ℝ q5 q1588 q1566)
   let q1590 := RankCircuits.Cash.Proof.node q1585 q1520
   let q1591 := RankCircuits.Cash.Proof.node q1588 q1566
   have q1592 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1586 q1589 (@RankCircuits.Cash.Proof.aj ℝ q5 q1590 q1591)
   let q1593 := RankCircuits.Cash.Proof.node q1475 q1237
   have q1594 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1237 q1475) (@RankCircuits.Cash.Proof.aj ℝ q5 q1339 q1593)
   let q1595 := RankCircuits.Cash.Proof.node q1339 q1593
   let q1596 := RankCircuits.Cash.Proof.node q1590 q1591
   have q1597 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1594 q1592 (@RankCircuits.Cash.Proof.aj ℝ q5 q1595 q1596)
   let q1598 := RankCircuits.Cash.Proof.node q1337 q1575
   have q1599 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1337 q1575) (@RankCircuits.Cash.Proof.aj ℝ q5 q1574 q1598)
   let q1600 := RankCircuits.Cash.Proof.node q1574 q1598
   let q1601 := RankCircuits.Cash.Proof.node q1489 q1321
   have q1602 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1599 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1321 q1489) (@RankCircuits.Cash.Proof.aj ℝ q5 q1600 q1601)
   have q1603 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1600 q1601) (RankCircuits.Cash.Proof.node q1595 q1596)
   have q1604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1602 q1597 q1603
   have q1605 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1346 q1581 q1604
   have q1606 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q764 (⟨512000000000, 0, 0⟩) (⟨0, 512000000000, 0⟩) rfl
   have q1607 := @RankCircuits.Cash.Proof.left1 ℝ _ q756 q771 q1368 RankCircuits.Cash.Proof.z q756 q1606 (@RankCircuits.Cash.Proof.azr ℝ q5 q756)
   have q1608 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q632 (⟨32000000000, 0, 0⟩) (⟨0, 32000000000, 0⟩) rfl
   have q1609 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨480453020073390565886329759938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps)
   have q1610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1608 q1609
   have q1611 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨480453020073390565886329759938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q736
   have q1612 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1610 q1611
   let q1613 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨480453020073390565886329759938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q736
   have q1614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1612 q1607 (@RankCircuits.Cash.Proof.aj ℝ q5 q1613 q756)
   have q1615 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨1039999999999940, 0, 0⟩) (⟨8, 0, 0⟩) (⟨1039999999999948, 0, 0⟩) rfl
   let q1616 := RankCircuits.Cash.Proof.leaf ⟨1039999999999948, 0, 0⟩ q174
   have q1617 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1615 (@RankCircuits.Cash.Proof.aj ℝ q5 q1616 q907)
   let q1618 := RankCircuits.Cash.Proof.node q1616 q907
   have q1619 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1617 (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q1618)
   let q1620 := RankCircuits.Cash.Proof.node q1613 q756
   have q1621 := @RankCircuits.Cash.Proof.aj ℝ q5 q1620 (RankCircuits.Cash.Proof.node q833 q1618)
   have q1622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1614 q1619 q1621
   have q1623 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q761 (⟨0, 1024000000000, 0⟩) (⟨1024000000000, 0, 0⟩) rfl
   have q1624 := @RankCircuits.Cash.Proof.right1 ℝ _ q1287 q1307 q772 RankCircuits.Cash.Proof.z q1287 q1623 (@RankCircuits.Cash.Proof.azr ℝ q5 q1287)
   let q1625 := RankCircuits.Cash.Proof.node q1272 q1287
   have q1626 := @RankCircuits.Cash.Proof.right1 ℝ _ q1272 (RankCircuits.Cash.Proof.node q1287 q1307) q772 q1287 q1625 q1624 (@RankCircuits.Cash.Proof.aj ℝ q5 q1272 q1287)
   have q1627 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1626 (@RankCircuits.Cash.Proof.aj ℝ q5 q1235 q1625)
   have q1628 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q788 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1629 := @RankCircuits.Cash.Proof.right0 ℝ _ q1182 q1206 q799 RankCircuits.Cash.Proof.z q1206 q1628 (@RankCircuits.Cash.Proof.azl ℝ q5 q1206)
   let q1630 := RankCircuits.Cash.Proof.node q1168 q1206
   have q1631 := @RankCircuits.Cash.Proof.right1 ℝ _ q1168 q1332 q799 q1206 q1630 q1629 (@RankCircuits.Cash.Proof.aj ℝ q5 q1168 q1206)
   let q1632 := RankCircuits.Cash.Proof.node q1235 q1625
   have q1633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1631 q1627 (@RankCircuits.Cash.Proof.aj ℝ q5 q1630 q1632)
   let q1634 := RankCircuits.Cash.Proof.node q1630 q1632
   have q1635 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1633 (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1634)
   have q1636 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1234 q1634) q1575
   have q1637 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1635 q1636
   have q1638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1622 q1637 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1639 := RankCircuits.Cash.Proof.node q1273 q757
   have q1640 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q757 q1273) (@RankCircuits.Cash.Proof.aj ℝ q5 q1639 q1251)
   let q1641 := RankCircuits.Cash.Proof.node q1639 q1251
   have q1642 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1640 (@RankCircuits.Cash.Proof.aj ℝ q5 q1308 q1641)
   have q1643 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1489 q737) (RankCircuits.Cash.Proof.node q1308 q1641)
   have q1644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q737 q1489) q1642 q1643
   have q1645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1638 q1644 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1646 := RankCircuits.Cash.Proof.node q717 q1169
   have q1647 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q717 q1169) (@RankCircuits.Cash.Proof.aj ℝ q5 q1646 q1583)
   let q1648 := RankCircuits.Cash.Proof.node q1646 q1583
   have q1649 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1647 (@RankCircuits.Cash.Proof.aj ℝ q5 q1648 q1520)
   let q1650 := RankCircuits.Cash.Proof.node q1648 q1520
   have q1651 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1650
   have q1652 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1649 q1651
   have q1653 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 32000000000, 0⟩) (⟨0, 1536000000000, 0⟩) (⟨0, 1568000000000, 0⟩) rfl
   let q1654 := RankCircuits.Cash.Proof.leaf ⟨0, 1568000000000, 0⟩ q231
   have q1655 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1653 (@RankCircuits.Cash.Proof.aj ℝ q5 q846 q1654)
   let q1656 := RankCircuits.Cash.Proof.node q846 q1654
   have q1657 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1655 (@RankCircuits.Cash.Proof.aj ℝ q5 q1656 q1566)
   let q1658 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1650
   let q1659 := RankCircuits.Cash.Proof.node q1656 q1566
   have q1660 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1652 q1657 (@RankCircuits.Cash.Proof.aj ℝ q5 q1658 q1659)
   let q1661 := RankCircuits.Cash.Proof.node q873 q1288
   have q1662 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q873 q1288) (@RankCircuits.Cash.Proof.aj ℝ q5 q1661 q1191)
   let q1663 := RankCircuits.Cash.Proof.node q1475 q830
   have q1664 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q830 q1475) (@RankCircuits.Cash.Proof.aj ℝ q5 q1663 q1237)
   let q1665 := RankCircuits.Cash.Proof.node q1661 q1191
   let q1666 := RankCircuits.Cash.Proof.node q1663 q1237
   have q1667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1662 q1664 (@RankCircuits.Cash.Proof.aj ℝ q5 q1665 q1666)
   let q1668 := RankCircuits.Cash.Proof.node q1665 q1666
   have q1669 := @RankCircuits.Cash.Proof.aj ℝ q5 q1668 (RankCircuits.Cash.Proof.node q1658 q1659)
   have q1670 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1667 q1660 q1669
   have q1671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1645 q1670 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1672 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q972 q1605 q1671
   let q1674 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1000) 1 RankCircuits.Cash.Proof.eps
   let q1675 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1674
   let q1676 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q997) 1 RankCircuits.Cash.Proof.eps
   let q1677 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1675 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1676)) q981
   have q1678 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q997
   have q1679 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1000
   let q1680 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1676
   have q1681 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1676 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1682 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1681 (@RankCircuits.Cash.Proof.azr ℝ q5 q1675)
   have q1683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1682 q990 (@RankCircuits.Cash.Proof.azr ℝ q5 q1675)
   have q1684 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1678 q984 q1679 q998 (@RankCircuits.Cash.Proof.aj ℝ q5 q1680 q988) q1683
   have q1686 := fun (q1673 : RankCircuits.Cash.L.D q1677 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1684 (RankCircuits.Cash.L.refute _ _ q1154) q1673
   have q1687 := @RankCircuits.Cash.L.unpackD ℝ q5 q1677 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1686)
   have q1688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q1689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1674) (@Eq.refl Bool true)
   have q1690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1676) rfl
   let q1691 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q1674
   let q1692 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q1676
   have q1693 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1689 q1690 (@RankCircuits.Cash.Proof.aj ℝ q5 q1691 q1692)
   let q1694 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q980
   have q1695 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1691 q1692) q1694
   have q1696 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1693 q1688 q1695
   have q1697 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q295
   have q1698 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q291
   let q1699 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q295) 1 RankCircuits.Cash.Proof.eps
   have q1700 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1699 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1701 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1699 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1702 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q291) 1 RankCircuits.Cash.Proof.eps
   let q1703 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1702
   have q1704 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1701 (@RankCircuits.Cash.Proof.azr ℝ q5 q1703)
   have q1705 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1697 q1698 q293 q1700 q1704
   have q1706 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1705)
   have q1707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1702) (@Eq.refl Bool true)
   have q1708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1699) (@Eq.refl Bool true)
   let q1709 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1702
   let q1710 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1699
   have q1711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1707 q1708 (@RankCircuits.Cash.Proof.aj ℝ q5 q1709 q1710)
   have q1712 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1436
   have q1713 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q850 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1714 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q850 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1715 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1436) 1 RankCircuits.Cash.Proof.eps
   let q1716 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1715
   have q1717 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1714 (@RankCircuits.Cash.Proof.azr ℝ q5 q1716)
   have q1718 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q853 q1712 q1438 q1713 q1717
   have q1719 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1718)
   have q1720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1715) (@Eq.refl Bool true)
   have q1721 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   let q1722 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1715
   let q1723 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q850
   have q1724 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1720 q1721 (@RankCircuits.Cash.Proof.aj ℝ q5 q1722 q1723)
   have q1725 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1016
   have q1726 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1021
   let q1727 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1016) 1 RankCircuits.Cash.Proof.eps
   have q1728 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1727 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1729 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1727 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1730 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1021) 1 RankCircuits.Cash.Proof.eps
   let q1731 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1730
   have q1732 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1729 (@RankCircuits.Cash.Proof.azr ℝ q5 q1731)
   have q1733 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1725 q1726 q1018 q1728 q1732
   have q1734 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1733)
   have q1735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1730) (@Eq.refl Bool true)
   have q1736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1727) (@Eq.refl Bool true)
   let q1737 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q1730
   let q1738 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q1727
   have q1739 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1735 q1736 (@RankCircuits.Cash.Proof.aj ℝ q5 q1737 q1738)
   have q1740 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q35
   let q1741 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
   have q1742 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1741 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1743 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1741 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1744 := @RankCircuits.Cash.Proof.left1 ℝ _ q234 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1741) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1741) RankCircuits.Cash.Proof.z q234 q1743 (@RankCircuits.Cash.Proof.azr ℝ q5 q234)
   have q1745 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1740 q28 q33 q1742 q1744
   have q1746 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1745)
   have q1747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19999999999999, 0, 0⟩) (⟨19999999999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) (@Eq.refl Bool true)
   have q1748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨19999999999999, 0, 0⟩) (⟨0, 39999999999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1741) (@Eq.refl Bool true)
   let q1749 := RankCircuits.Cash.Proof.leaf ⟨19999999999999, 0, 0⟩ q233
   let q1750 := RankCircuits.Cash.Proof.leaf ⟨0, 39999999999998, 0⟩ q1741
   have q1751 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1747 q1748 (@RankCircuits.Cash.Proof.aj ℝ q5 q1749 q1750)
   have q1752 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1734 q1739) (RankCircuits.Cash.Proof.heqMul _ _ _ q1746 q1751) (@RankCircuits.Cash.Proof.right0 ℝ _ q1749 q1750 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1737 q1738 q1749 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1737 q1749) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1738)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1750))
   have q1753 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1719 q1724) q1752 (@RankCircuits.Cash.Proof.both ℝ _ q1722 q1723 _ q1750 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1738 q1722 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1722 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1738)) (@RankCircuits.Cash.Proof.aj ℝ _ q1723 q1750) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1754 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q440
   let q1755 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q440) 1 RankCircuits.Cash.Proof.eps
   have q1756 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1755 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1757 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1755 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1758 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1755
   let q1759 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1755
   have q1760 := @RankCircuits.Cash.Proof.left1 ℝ _ q1489 q1758 q1759 RankCircuits.Cash.Proof.z q1489 q1757 (@RankCircuits.Cash.Proof.azr ℝ q5 q1489)
   have q1761 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1754 (RankCircuits.Cash.L.linkGiven _ _ _ q420 q1479) q419 q1756 q1760
   have q1762 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1761)
   have q1763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1480) (@Eq.refl Bool true)
   have q1764 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1755) (@Eq.refl Bool true)
   have q1765 := @RankCircuits.Cash.Proof.mulL ℝ _ q1489 q1758 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1484 q1759 (RankCircuits.Cash.Proof.node q1484 q1759) q1763 q1764
     (@RankCircuits.Cash.Proof.aj ℝ q5 q1484 q1759)
   have q1766 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1753 (RankCircuits.Cash.Proof.heqMul _ _ _ q1762 q1765) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1484 q1759 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1738 q1484 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1484) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1738)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1759) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1768 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1380 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q726)) q1107
   have q1769 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1770 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q726
   have q1771 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1769 (@RankCircuits.Cash.Proof.azl ℝ q5 q1770)
   have q1772 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1771 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q1770)
   have q1773 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1375 q1101 q724 q312 (@RankCircuits.Cash.Proof.aj ℝ q5 q1380 q1107) q1772
   have q1774 := @RankCircuits.Cash.L.weaken ℝ _ q311 1 3 rfl (RankCircuits.Cash.L.refute _ _ q340)
   have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1776 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q726 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1777 := @RankCircuits.Cash.Proof.both ℝ _ q1380 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q726) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1379) q1770 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1775 q1776 q134
   have q1778 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1777 q1223 q134
   have q1780 := fun (q1767 : RankCircuits.Cash.L.D q1768 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1773 q1774 (RankCircuits.Cash.L.negD _ _ _ q1778 q1767)
   have q1781 := @RankCircuits.Cash.L.unpackD ℝ q5 q1768 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1780)
   have q1782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q1783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1379) rfl
   have q1784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q726) rfl
   let q1785 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q1379
   let q1786 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q726
   have q1787 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1783 q1784 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1786)
   let q1788 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q1106
   have q1789 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q1786) q1788
   have q1790 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1787 q1782 q1789
   let q1791 := RankCircuits.Cash.Proof.node q1722 (RankCircuits.Cash.Proof.node q1737 q1749)
   let q1792 := RankCircuits.Cash.Proof.node q1791 q1484
   let q1793 := RankCircuits.Cash.Proof.node q1792 q1786
   have q1794 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1792 q1786) (@RankCircuits.Cash.Proof.aj ℝ q5 q1793 q1738)
   let q1795 := RankCircuits.Cash.Proof.node q1793 q1738
   have q1796 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1794 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1795)
   let q1797 := RankCircuits.Cash.Proof.node q1788 q1750
   have q1798 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1750 q1788) (@RankCircuits.Cash.Proof.aj ℝ q5 q1723 q1797)
   let q1799 := RankCircuits.Cash.Proof.node q1723 q1797
   have q1800 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1798 (@RankCircuits.Cash.Proof.aj ℝ q5 q1799 q1759)
   let q1801 := RankCircuits.Cash.Proof.node q1799 q1759
   have q1802 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q1795) q1801
   have q1803 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1796 q1800 q1802
   have q1804 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1766 (RankCircuits.Cash.Proof.heqMul _ _ _ q1781 q1790) q1803
   let q1805 := RankCircuits.Cash.Proof.node q1709 q1793
   let q1806 := RankCircuits.Cash.Proof.node q1710 q1738
   have q1807 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1709 q1793) (@RankCircuits.Cash.Proof.aj ℝ q5 q1710 q1738) (@RankCircuits.Cash.Proof.aj ℝ q5 q1805 q1806)
   let q1808 := RankCircuits.Cash.Proof.node q1805 q1806
   have q1809 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1807 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1808)
   have q1810 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q1808) q1801
   have q1811 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1809 q1810
   have q1812 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1706 q1711) q1804 q1811
   let q1813 := RankCircuits.Cash.Proof.node q1691 q1805
   have q1814 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1691 q1805) (@RankCircuits.Cash.Proof.aj ℝ q5 q1813 q1692)
   let q1815 := RankCircuits.Cash.Proof.node q1813 q1692
   have q1816 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1814 (@RankCircuits.Cash.Proof.aj ℝ q5 q1815 q1806)
   let q1817 := RankCircuits.Cash.Proof.node q1815 q1806
   have q1818 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1816 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1817)
   let q1819 := RankCircuits.Cash.Proof.node q1759 q1694
   have q1820 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1694 q1759) (@RankCircuits.Cash.Proof.aj ℝ q5 q1799 q1819)
   have q1821 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q1817) (RankCircuits.Cash.Proof.node q1799 q1819)
   have q1822 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1818 q1820 q1821
   have q1823 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1687 q1696) q1812 q1822
   let q1825 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1012) 1 RankCircuits.Cash.Proof.eps
   let q1826 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1825
   let q1827 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1009) 1 RankCircuits.Cash.Proof.eps
   let q1828 := RankCircuits.Cash.Proof.node q1826 (RankCircuits.Cash.Proof.node q981 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1827))
   have q1829 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1009
   have q1830 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1012
   let q1831 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1827
   have q1832 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1827 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q990 q1832 q134
   have q1834 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1833 (@RankCircuits.Cash.Proof.azr ℝ q5 q1826)
   have q1835 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1829 q984 q1830 q1010 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1831 q988) q1834
   have q1837 := fun (q1824 : RankCircuits.Cash.L.D q1828 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1835 (RankCircuits.Cash.L.refute _ _ q1146) q1824
   have q1838 := @RankCircuits.Cash.L.unpackD ℝ q5 q1828 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1837)
   have q1839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1825) (@Eq.refl Bool true)
   have q1840 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q1841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1827) rfl
   have q1842 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1840 q1841 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1843 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q1825
   let q1844 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q980
   let q1845 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q1827
   let q1846 := RankCircuits.Cash.Proof.node q1844 q1845
   have q1847 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1839 q1842 (@RankCircuits.Cash.Proof.aj ℝ q5 q1843 q1846)
   have q1848 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q454
   have q1849 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q452
   let q1850 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q454) 1 RankCircuits.Cash.Proof.eps
   have q1851 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1850 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1852 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1850 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1853 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q452) 1 RankCircuits.Cash.Proof.eps
   let q1854 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1853
   have q1855 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1852 (@RankCircuits.Cash.Proof.azr ℝ q5 q1854)
   have q1856 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1848 q1849 q399 q1851 q1855
   have q1857 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1856)
   have q1858 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1853) (@Eq.refl Bool true)
   have q1859 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1850) (@Eq.refl Bool true)
   let q1860 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1853
   let q1861 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1850
   have q1862 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1858 q1859 (@RankCircuits.Cash.Proof.aj ℝ q5 q1860 q1861)
   have q1863 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1838 q1847) (RankCircuits.Cash.Proof.heqMul _ _ _ q1857 q1862) (@RankCircuits.Cash.Proof.left0 ℝ _ q1843 q1846 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1860 q1861 q1843 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1843 q1860) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1861)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1846))
   have q1864 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q299
   have q1865 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1530 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1866 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1530 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1867 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q299) 1 RankCircuits.Cash.Proof.eps
   let q1868 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1867
   have q1869 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1866 (@RankCircuits.Cash.Proof.azl ℝ q5 q1868)
   have q1870 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1526 q1864 q300 q1865 q1869
   have q1871 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1867 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1872 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1866 q1871 q134
   have q1873 := RankCircuits.Cash.L.negD _ _ 4 q1872 (RankCircuits.Cash.L.packD _ _ q1870)
   have q1874 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1530) rfl
   have q1875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1867) rfl
   let q1876 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1867
   have q1877 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1874 q1875 (@RankCircuits.Cash.Proof.aj ℝ q5 q1531 q1876)
   have q1878 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q1877 q1873
   have q1879 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1531 q1876) RankCircuits.Cash.Proof.Kind.eq q1878
   have q1880 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1530) rfl
   have q1881 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1867) rfl
   let q1882 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q1530
   let q1883 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1867
   have q1884 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1880 q1881 (@RankCircuits.Cash.Proof.aj ℝ q5 q1882 q1883)
   let q1885 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)
   have q1886 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1885
   let q1887 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)
   have q1888 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1887
   have q1889 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q31
   have q1890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1889 rfl
   let q1891 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1885) 1 RankCircuits.Cash.Proof.eps
   have q1892 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1891 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1893 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1891 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1894 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1887) 1 RankCircuits.Cash.Proof.eps
   let q1895 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1894
   have q1896 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1893 (@RankCircuits.Cash.Proof.azr ℝ q5 q1895)
   have q1897 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1886 q1888 q1890 q1892 q1896
   have q1898 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1897)
   have q1899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1894) (@Eq.refl Bool true)
   have q1900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1891) (@Eq.refl Bool true)
   let q1901 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1894
   let q1902 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1891
   have q1903 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1899 q1900 (@RankCircuits.Cash.Proof.aj ℝ q5 q1901 q1902)
   have q1904 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1879 q1884) (RankCircuits.Cash.Proof.heqMul _ _ _ q1898 q1903) (@RankCircuits.Cash.Proof.right0 ℝ _ q1901 q1902 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1882 q1883 q1901 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1883 q1901) (@RankCircuits.Cash.Proof.aj ℝ _ q1882 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1902))
   let q1905 := RankCircuits.Cash.Proof.node q1843 q1860
   let q1906 := RankCircuits.Cash.Proof.node q1883 q1901
   let q1907 := RankCircuits.Cash.Proof.node q1905 q1906
   have q1908 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1905 q1906) (@RankCircuits.Cash.Proof.aj ℝ q5 q1907 q1861)
   let q1909 := RankCircuits.Cash.Proof.node q1907 q1861
   have q1910 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1908 (@RankCircuits.Cash.Proof.aj ℝ q5 q1882 q1909)
   have q1911 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1882 q1909) (RankCircuits.Cash.Proof.node q1902 q1846)
   have q1912 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1910 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1846 q1902) q1911
   have q1913 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1863 q1904 q1912
   have q1914 := RankCircuits.Cash.Proof.preB q21 _ _ _ 5000 5000 q31
   have q1915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1914 rfl
   let q1916 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 5000 RankCircuits.Cash.Proof.eps)
   have q1917 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1916
   let q1918 := RankCircuits.Cash.Proof.pre q21 10000 RankCircuits.Cash.Proof.eps
   let q1919 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1918
   have q1920 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1919
   let q1921 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1916) 1 RankCircuits.Cash.Proof.eps
   have q1922 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1921 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1923 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1921 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1924 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1919) 1 RankCircuits.Cash.Proof.eps
   let q1925 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1924
   have q1926 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1923 (@RankCircuits.Cash.Proof.azr ℝ q5 q1925)
   have q1927 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1917 q1920 q1915 q1922 q1926
   have q1928 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1927)
   have q1929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000000, 0, 0⟩) (⟨2000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1924) rfl
   have q1930 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2000000000, 0, 0⟩) (⟨0, 4000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1921) (@Eq.refl Bool true)
   let q1931 := RankCircuits.Cash.Proof.leaf ⟨2000000000, 0, 0⟩ q1924
   let q1932 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ q1921
   have q1933 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1929 q1930 (@RankCircuits.Cash.Proof.aj ℝ q5 q1931 q1932)
   let q1934 := RankCircuits.Cash.Proof.node q1907 q1931
   have q1935 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1907 q1931) (@RankCircuits.Cash.Proof.aj ℝ q5 q1934 q1861)
   let q1936 := RankCircuits.Cash.Proof.node q1934 q1861
   have q1937 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1935 (@RankCircuits.Cash.Proof.aj ℝ q5 q1882 q1936)
   let q1938 := RankCircuits.Cash.Proof.node q1902 q1932
   have q1939 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1902 q1932) (@RankCircuits.Cash.Proof.aj ℝ q5 q1938 q1846)
   have q1940 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1882 q1936) (RankCircuits.Cash.Proof.node q1938 q1846)
   have q1941 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1937 q1939 q1940
   have q1942 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1913 (RankCircuits.Cash.Proof.heqMul _ _ _ q1928 q1933) q1941
   have q1943 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q975 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1944 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q975 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1945 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q975) q1680 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q975) RankCircuits.Cash.Proof.z q1680 q1944 (@RankCircuits.Cash.Proof.azl ℝ q5 q1680)
   have q1946 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q985 q1678 q995 q1943 q1945
   have q1947 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1676 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1948 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1944 q1947 q134
   have q1949 := RankCircuits.Cash.L.negD _ _ 4 q1948 (RankCircuits.Cash.L.packD _ _ q1946)
   have q1950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q975) rfl
   have q1951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1676) rfl
   let q1952 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1676
   have q1953 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1950 q1951 (@RankCircuits.Cash.Proof.aj ℝ q5 q976 q1952)
   have q1954 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q1953 q1949
   have q1955 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q976 q1952) RankCircuits.Cash.Proof.Kind.eq q1954
   have q1956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q975) rfl
   have q1957 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20480000, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1676) rfl
   let q1958 := RankCircuits.Cash.Proof.leaf ⟨0, 20480000, 0⟩ q975
   let q1959 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q1676
   have q1960 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1956 q1957 (@RankCircuits.Cash.Proof.aj ℝ q5 q1958 q1959)
   let q1962 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1850)) q1107
   have q1963 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1964 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1850
   have q1965 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1963 (@RankCircuits.Cash.Proof.azl ℝ q5 q1964)
   have q1966 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1965 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q1964)
   have q1967 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1261 q1101 q1848 q396 (@RankCircuits.Cash.Proof.aj ℝ q5 q1266 q1107) q1966
   have q1968 := @RankCircuits.Cash.L.weaken ℝ _ q454 1 3 rfl (RankCircuits.Cash.L.refute _ _ q500)
   have q1969 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1970 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1850 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1971 := @RankCircuits.Cash.Proof.both ℝ _ q1266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1850) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1265) q1964 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1969 q1970 q134
   have q1972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1971 q1223 q134
   have q1974 := fun (q1961 : RankCircuits.Cash.L.D q1962 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1967 q1968 (RankCircuits.Cash.L.negD _ _ _ q1972 q1961)
   have q1975 := @RankCircuits.Cash.L.unpackD ℝ q5 q1962 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1974)
   have q1976 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q1977 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1265) rfl
   have q1978 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1850) rfl
   let q1979 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1265
   let q1980 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1850
   have q1981 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1977 q1978 (@RankCircuits.Cash.Proof.aj ℝ q5 q1979 q1980)
   let q1982 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1106
   have q1983 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1979 q1980) q1982
   have q1984 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1981 q1976 q1983
   have q1985 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1955 q1960) (RankCircuits.Cash.Proof.heqMul _ _ _ q1975 q1984) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1982 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q1958 q1959 q1979 q1980 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1958 q1979) (@RankCircuits.Cash.Proof.aj ℝ _ q1959 q1980) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1982))
   have q1986 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q472
   have q1987 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q470
   let q1988 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q472) 1 RankCircuits.Cash.Proof.eps
   have q1989 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1988 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1990 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1988 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1991 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q470) 1 RankCircuits.Cash.Proof.eps
   let q1992 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1991
   have q1993 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1990 (@RankCircuits.Cash.Proof.azr ℝ q5 q1992)
   have q1994 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1986 q1987 q378 q1989 q1993
   have q1995 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1994)
   have q1996 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1991) (@Eq.refl Bool true)
   have q1997 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4096, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1988) (@Eq.refl Bool true)
   let q1998 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q1991
   let q1999 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q1988
   have q2000 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1996 q1997 (@RankCircuits.Cash.Proof.aj ℝ q5 q1998 q1999)
   let q2001 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3 RankCircuits.Cash.Proof.eps)
   have q2002 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2001
   let q2003 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6 RankCircuits.Cash.Proof.eps)
   have q2004 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2003
   let q2005 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2001) 1 RankCircuits.Cash.Proof.eps
   have q2006 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2005 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2007 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2005 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2008 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2003) 1 RankCircuits.Cash.Proof.eps
   let q2009 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2008
   have q2010 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2007 (@RankCircuits.Cash.Proof.azr ℝ q5 q2009)
   have q2011 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2002 q2004 q1062 q2006 q2010
   have q2012 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2011)
   have q2013 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327680000, 0, 0⟩) (⟨327680000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2008) (@Eq.refl Bool true)
   have q2014 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨327680000, 0, 0⟩) (⟨0, 655360000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2005) (@Eq.refl Bool true)
   let q2015 := RankCircuits.Cash.Proof.leaf ⟨327680000, 0, 0⟩ q2008
   let q2016 := RankCircuits.Cash.Proof.leaf ⟨0, 655360000, 0⟩ q2005
   have q2017 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2013 q2014 (@RankCircuits.Cash.Proof.aj ℝ q5 q2015 q2016)
   have q2018 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1995 q2000) (RankCircuits.Cash.Proof.heqMul _ _ _ q2012 q2017) (@RankCircuits.Cash.Proof.right0 ℝ _ q2015 q2016 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1998 q1999 q2015 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1998 q2015) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1999)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2016))
   let q2019 := RankCircuits.Cash.Proof.node q1959 q1980
   let q2020 := RankCircuits.Cash.Proof.node q1998 q2015
   let q2021 := RankCircuits.Cash.Proof.node q2019 q2020
   have q2022 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2019 q2020) (@RankCircuits.Cash.Proof.aj ℝ q5 q2021 q1999)
   let q2023 := RankCircuits.Cash.Proof.node q1958 q1979
   let q2024 := RankCircuits.Cash.Proof.node q2021 q1999
   have q2025 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2022 (@RankCircuits.Cash.Proof.aj ℝ q5 q2023 q2024)
   have q2026 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2023 q2024) (RankCircuits.Cash.Proof.node q1982 q2016)
   have q2027 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2025 (@RankCircuits.Cash.Proof.aj ℝ q5 q1982 q2016) q2026
   have q2028 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1985 q2018 q2027
   have q2029 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1850 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q2030 := @RankCircuits.Cash.Proof.right1 ℝ _ q1959 q1980 q1861 RankCircuits.Cash.Proof.z q1959 q2029 (@RankCircuits.Cash.Proof.azr ℝ q5 q1959)
   let q2031 := RankCircuits.Cash.Proof.node q1959 q2020
   have q2032 := @RankCircuits.Cash.Proof.right0 ℝ _ q2019 q2020 q1861 q1959 q2031 q2030 (@RankCircuits.Cash.Proof.aj ℝ q5 q1959 q2020)
   have q2033 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2032 (@RankCircuits.Cash.Proof.aj ℝ q5 q1934 q2031)
   let q2034 := RankCircuits.Cash.Proof.node q1934 q2031
   have q2035 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2033 (@RankCircuits.Cash.Proof.aj ℝ q5 q2034 q1999)
   let q2036 := RankCircuits.Cash.Proof.node q2023 q1882
   let q2037 := RankCircuits.Cash.Proof.node q2034 q1999
   have q2038 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1882 q2023) q2035 (@RankCircuits.Cash.Proof.aj ℝ q5 q2036 q2037)
   let q2039 := RankCircuits.Cash.Proof.node q1932 q1982
   have q2040 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1932 q1982) (@RankCircuits.Cash.Proof.aj ℝ q5 q1902 q2039)
   let q2041 := RankCircuits.Cash.Proof.node q1844 q2016
   have q2042 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1844 q2016) (@RankCircuits.Cash.Proof.aj ℝ q5 q2041 q1845)
   let q2043 := RankCircuits.Cash.Proof.node q1902 q2039
   let q2044 := RankCircuits.Cash.Proof.node q2041 q1845
   have q2045 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2040 q2042 (@RankCircuits.Cash.Proof.aj ℝ q5 q2043 q2044)
   have q2046 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2036 q2037) (RankCircuits.Cash.Proof.node q2043 q2044)
   have q2047 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2038 q2045 q2046
   have q2048 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1942 q2028 q2047
   have q2049 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1676 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
   have q2050 := @RankCircuits.Cash.Proof.right0 ℝ _ q1959 q2020 q1692 RankCircuits.Cash.Proof.z q2020 q2049 (@RankCircuits.Cash.Proof.azl ℝ q5 q2020)
   let q2051 := RankCircuits.Cash.Proof.node q1934 q2020
   have q2052 := @RankCircuits.Cash.Proof.right1 ℝ _ q1934 q2031 q1692 q2020 q2051 q2050 (@RankCircuits.Cash.Proof.aj ℝ q5 q1934 q2020)
   have q2053 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2052 (@RankCircuits.Cash.Proof.aj ℝ q5 q1813 q2051)
   let q2054 := RankCircuits.Cash.Proof.node q1738 q1999
   have q2055 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1738 q1999) (@RankCircuits.Cash.Proof.aj ℝ q5 q1710 q2054)
   let q2056 := RankCircuits.Cash.Proof.node q1813 q2051
   let q2057 := RankCircuits.Cash.Proof.node q1710 q2054
   have q2058 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2053 q2055 (@RankCircuits.Cash.Proof.aj ℝ q5 q2056 q2057)
   let q2059 := RankCircuits.Cash.Proof.node q1785 q1882
   have q2060 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1882) (@RankCircuits.Cash.Proof.aj ℝ q5 q2023 q2059)
   have q2061 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2023 q2059) (RankCircuits.Cash.Proof.node q2056 q2057)
   have q2062 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2060 q2058 q2061
   have q2063 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 4096, 0⟩) (⟨128, 0, 0⟩) (⟨0, 3968, 0⟩) rfl
   let q2064 := RankCircuits.Cash.Proof.leaf ⟨0, 3968, 0⟩ q1106
   have q2065 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2063 (@RankCircuits.Cash.Proof.aj ℝ q5 q2064 q1750)
   let q2066 := RankCircuits.Cash.Proof.node q2064 q1750
   have q2067 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2065 (@RankCircuits.Cash.Proof.aj ℝ q5 q1932 q2066)
   let q2068 := RankCircuits.Cash.Proof.node q1723 q1902
   have q2069 := @RankCircuits.Cash.Proof.aj ℝ q5 q2068 (RankCircuits.Cash.Proof.node q1932 q2066)
   have q2070 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1723 q1902) q2067 q2069
   have q2071 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 10240000, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 12800000, 0⟩) rfl
   let q2072 := RankCircuits.Cash.Proof.leaf ⟨0, 12800000, 0⟩ q980
   have q2073 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2071 (@RankCircuits.Cash.Proof.aj ℝ q5 q2072 q2016)
   let q2074 := RankCircuits.Cash.Proof.node q2072 q2016
   have q2075 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2073 (@RankCircuits.Cash.Proof.aj ℝ q5 q1759 q2074)
   have q2076 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1759 q2074) q1845
   have q2077 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2075 q2076
   have q2078 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2070 q2077 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2079 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2062 q2078 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2080 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1823 q2048 q2079
   have q2081 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q474
   have q2082 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2083 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2084 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q474) 1 RankCircuits.Cash.Proof.eps
   let q2085 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2084
   have q2086 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2083 (@RankCircuits.Cash.Proof.azl ℝ q5 q2085)
   have q2087 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1216 q2081 q374 q2082 q2086
   have q2088 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2084 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2089 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2083 q2088 q134
   have q2090 := RankCircuits.Cash.L.negD _ _ 4 q2089 (RankCircuits.Cash.L.packD _ _ q2087)
   have q2091 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1213) rfl
   have q2092 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2084) rfl
   have q2093 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2091 q2092 (@RankCircuits.Cash.Proof.aj ℝ _ q1218 _)
   have q2094 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2093 q2090
   have q2095 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1218 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2084)) RankCircuits.Cash.Proof.Kind.eq q2094
   have q2096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32768, 0, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1213) rfl
   have q2097 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32768, 0, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2084) rfl
   have q2098 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2096 q2097 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q464) 1 RankCircuits.Cash.Proof.eps
   let q2101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2100
   let q2102 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q466) 1 RankCircuits.Cash.Proof.eps
   let q2103 := RankCircuits.Cash.Proof.node q2101 (RankCircuits.Cash.Proof.node q1112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2102))
   have q2104 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q466
   have q2105 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q464
   let q2106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2102
   have q2107 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2108 := @RankCircuits.Cash.Proof.both ℝ _ q1112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2102) q1107 q2106 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1110 q2107 q134
   have q2109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2108 (@RankCircuits.Cash.Proof.azr ℝ q5 q2101)
   have q2110 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2104 q1101 q2105 q384 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2106 q1107) q2109
   have q2111 := @RankCircuits.Cash.L.weaken ℝ _ q464 1 3 rfl (RankCircuits.Cash.L.refute _ _ q490)
   have q2113 := fun (q2099 : RankCircuits.Cash.L.D q2103 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2110 q2111 q2099
   have q2114 := @RankCircuits.Cash.L.unpackD ℝ q5 q2103 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2113)
   have q2115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2100) (@Eq.refl Bool true)
   have q2116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q2117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2102) (@Eq.refl Bool true)
   let q2118 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q1106
   let q2119 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q2102
   have q2120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2116 q2117 (@RankCircuits.Cash.Proof.aj ℝ q5 q2118 q2119)
   let q2121 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q2100
   have q2122 := @RankCircuits.Cash.Proof.aj ℝ q5 q2121 (RankCircuits.Cash.Proof.node q2118 q2119)
   have q2123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2115 q2120 q2122
   have q2124 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2095 q2098) (RankCircuits.Cash.Proof.heqMul _ _ _ q2114 q2123) (@RankCircuits.Cash.Proof.right0 ℝ _ q2121 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q2121 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2121) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12 RankCircuits.Cash.Proof.eps)
   have q2126 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2125
   have q2127 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2008 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2008 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2129 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2125) 1 RankCircuits.Cash.Proof.eps
   let q2130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2129
   have q2131 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2128 (@RankCircuits.Cash.Proof.azl ℝ q5 q2130)
   have q2132 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2004 q2126 q1064 q2127 q2131
   have q2133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2128 q2133 q134
   have q2135 := RankCircuits.Cash.L.negD _ _ 4 q2134 (RankCircuits.Cash.L.packD _ _ q2132)
   have q2136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2008) rfl
   have q2137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   let q2138 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2129
   have q2139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2136 q2137 (@RankCircuits.Cash.Proof.aj ℝ q5 q2009 q2138)
   have q2140 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2139 q2135
   have q2141 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2009 q2138) RankCircuits.Cash.Proof.Kind.eq q2140
   have q2142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327680000, 0⟩) (⟨0, 327680000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2008) rfl
   have q2143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 327680000, 0⟩) (⟨163840000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   let q2144 := RankCircuits.Cash.Proof.leaf ⟨0, 327680000, 0⟩ q2008
   let q2145 := RankCircuits.Cash.Proof.leaf ⟨163840000, 0, 0⟩ q2129
   have q2146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2142 q2143 (@RankCircuits.Cash.Proof.aj ℝ q5 q2144 q2145)
   have q2147 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q658
   have q2148 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1348 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1348 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q658) 1 RankCircuits.Cash.Proof.eps
   let q2151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2150
   have q2152 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2149 (@RankCircuits.Cash.Proof.azl ℝ q5 q2151)
   have q2153 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1350 q2147 q659 q2148 q2152
   have q2154 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2149 q2154 q134
   have q2156 := RankCircuits.Cash.L.negD _ _ 4 q2155 (RankCircuits.Cash.L.packD _ _ q2153)
   have q2157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1348) rfl
   have q2158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q2159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2157 q2158 (@RankCircuits.Cash.Proof.aj ℝ _ q1352 _)
   have q2160 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2159 q2156
   have q2161 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1352 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2150)) RankCircuits.Cash.Proof.Kind.eq q2160
   have q2162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512000000000, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1348) rfl
   have q2163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512000000000, 0⟩) (⟨256000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q2164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2162 q2163 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2165 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2141 q2146) (RankCircuits.Cash.Proof.heqMul _ _ _ q2161 q2164) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2144 q2145 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2145 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2144 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2166 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q679
   have q2167 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q676
   let q2168 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q679) 1 RankCircuits.Cash.Proof.eps
   have q2169 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2168 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2170 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2168 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2171 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q676) 1 RankCircuits.Cash.Proof.eps
   let q2172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2171
   have q2173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2170 (@RankCircuits.Cash.Proof.azr ℝ q5 q2172)
   have q2174 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2166 q2167 q677 q2169 q2173
   have q2175 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2174)
   have q2176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048000000000, 0, 0⟩) (⟨2048000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2171) (@Eq.refl Bool true)
   have q2177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048000000000, 0, 0⟩) (⟨0, 4096000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2168) (@Eq.refl Bool true)
   let q2178 := RankCircuits.Cash.Proof.leaf ⟨2048000000000, 0, 0⟩ q2171
   let q2179 := RankCircuits.Cash.Proof.leaf ⟨0, 4096000000000, 0⟩ q2168
   have q2180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2176 q2177 (@RankCircuits.Cash.Proof.aj ℝ q5 q2178 q2179)
   let q2181 := RankCircuits.Cash.Proof.node q2145 (RankCircuits.Cash.Proof.leaf ⟨256000000000, 0, 0⟩ q2150)
   let q2182 := RankCircuits.Cash.Proof.node q2181 q2178
   have q2183 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2181 q2178) (@RankCircuits.Cash.Proof.aj ℝ q5 q2144 q2182)
   let q2184 := RankCircuits.Cash.Proof.leaf ⟨0, 512000000000, 0⟩ q1348
   let q2185 := RankCircuits.Cash.Proof.node q2144 q2182
   have q2186 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2183 (@RankCircuits.Cash.Proof.aj ℝ q5 q2184 q2185)
   have q2187 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2184 q2185) q2179
   have q2188 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2186 q2187
   have q2189 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2165 (RankCircuits.Cash.Proof.heqMul _ _ _ q2175 q2180) q2188
   have q2190 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1867 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2191 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1867 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2192 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1699)
   have q2193 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2191 q2192
   have q2194 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1864 q1697 q297 q2190 q2193
   have q2195 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1699 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2196 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1867) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1699) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1867) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1699) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2191 q2195 q134
   have q2197 := RankCircuits.Cash.L.negD _ _ 4 q2196 (RankCircuits.Cash.L.packD _ _ q2194)
   have q2198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1867) rfl
   have q2199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1699) rfl
   let q2200 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1699
   have q2201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2198 q2199 (@RankCircuits.Cash.Proof.aj ℝ q5 q1868 q2200)
   have q2202 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2201 q2197
   have q2203 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1868 q2200) RankCircuits.Cash.Proof.Kind.eq q2202
   have q2204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1867) rfl
   have q2205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1699) rfl
   let q2206 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q1867
   let q2207 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1699
   have q2208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2204 q2205 (@RankCircuits.Cash.Proof.aj ℝ q5 q2206 q2207)
   have q2209 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q673
   let q2210 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q673) 1 RankCircuits.Cash.Proof.eps
   have q2211 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2210 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2212 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2210 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2213 := @RankCircuits.Cash.Proof.left1 ℝ _ q1295 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2210) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2210) RankCircuits.Cash.Proof.z q1295 q2212 (@RankCircuits.Cash.Proof.azr ℝ q5 q1295)
   have q2214 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2209 q1294 q671 q2211 q2213
   have q2215 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2214)
   have q2216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1292) rfl
   have q2217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨0, 2048000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2210) (@Eq.refl Bool true)
   let q2218 := RankCircuits.Cash.Proof.leaf ⟨1024000000000, 0, 0⟩ q1292
   let q2219 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000000000, 0⟩ q2210
   have q2220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2216 q2217 (@RankCircuits.Cash.Proof.aj ℝ q5 q2218 q2219)
   have q2221 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2203 q2208) (RankCircuits.Cash.Proof.heqMul _ _ _ q2215 q2220) (@RankCircuits.Cash.Proof.right0 ℝ _ q2218 q2219 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2206 q2207 q2218 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2207 q2218) (@RankCircuits.Cash.Proof.aj ℝ _ q2206 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2219))
   let q2222 := RankCircuits.Cash.Proof.node q2207 q2218
   let q2223 := RankCircuits.Cash.Proof.node q2206 q2144
   let q2224 := RankCircuits.Cash.Proof.node q2182 q2222
   have q2225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2144 q2206) (@RankCircuits.Cash.Proof.aj ℝ q5 q2182 q2222) (@RankCircuits.Cash.Proof.aj ℝ q5 q2223 q2224)
   let q2226 := RankCircuits.Cash.Proof.node q2223 q2224
   have q2227 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2225 (@RankCircuits.Cash.Proof.aj ℝ q5 q2184 q2226)
   have q2228 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2184 q2226) (RankCircuits.Cash.Proof.node q2179 q2219)
   have q2229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2227 (@RankCircuits.Cash.Proof.aj ℝ q5 q2179 q2219) q2228
   have q2230 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2189 q2221 q2229
   let q2231 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q1213
   let q2232 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q2084) q2121
   let q2233 := RankCircuits.Cash.Proof.node q2232 q2224
   have q2234 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2232 q2224) (@RankCircuits.Cash.Proof.aj ℝ q5 q2223 q2233)
   let q2235 := RankCircuits.Cash.Proof.node q2231 q2184
   let q2236 := RankCircuits.Cash.Proof.node q2223 q2233
   have q2237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2231 q2184) q2234 (@RankCircuits.Cash.Proof.aj ℝ q5 q2235 q2236)
   let q2238 := RankCircuits.Cash.Proof.node q2119 q2219
   have q2239 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2119 q2219) (@RankCircuits.Cash.Proof.aj ℝ q5 q2179 q2238)
   let q2240 := RankCircuits.Cash.Proof.node q2179 q2238
   have q2241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2239 (@RankCircuits.Cash.Proof.aj ℝ q5 q2118 q2240)
   have q2242 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2235 q2236) (RankCircuits.Cash.Proof.node q2118 q2240)
   have q2243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2237 q2241 q2242
   have q2244 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2124 q2230 q2243
   have q2245 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q460
   let q2246 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q460) 1 RankCircuits.Cash.Proof.eps
   have q2247 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2246 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2248 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2246 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2249 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1262)
   have q2250 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2248 q2249
   have q2251 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2245 q1260 q391 q2247 q2250
   have q2252 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2251)
   have q2253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1262) rfl
   have q2254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 256, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2246) (@Eq.refl Bool true)
   let q2255 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q1262
   let q2256 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q2246
   have q2257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2253 q2254 (@RankCircuits.Cash.Proof.aj ℝ q5 q2255 q2256)
   have q2258 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1029
   let q2259 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1029) 1 RankCircuits.Cash.Proof.eps
   have q2260 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2259 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2261 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2259 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2262 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q746)
   have q2263 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2261 q2262
   have q2264 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2258 q741 q1031 q2260 q2263
   have q2265 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2264)
   have q2266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160000, 0, 0⟩) (⟨160000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q746) rfl
   have q2267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨160000, 0, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2259) (@Eq.refl Bool true)
   let q2268 := RankCircuits.Cash.Proof.leaf ⟨160000, 0, 0⟩ q746
   let q2269 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q2259
   have q2270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2266 q2267 (@RankCircuits.Cash.Proof.aj ℝ q5 q2268 q2269)
   have q2271 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2252 q2257) (RankCircuits.Cash.Proof.heqMul _ _ _ q2265 q2270) (@RankCircuits.Cash.Proof.both ℝ _ q2255 q2256 q2268 q2269 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q2255 q2268) (@RankCircuits.Cash.Proof.ajs ℝ _ q2256 q2269) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2273 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1703 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1241)) q1107
   have q2274 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1702 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1241
   have q2276 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2274 (@RankCircuits.Cash.Proof.azl ℝ q5 q2275)
   have q2277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2276 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q2275)
   have q2278 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1698 q1101 q1240 q289 (@RankCircuits.Cash.Proof.aj ℝ q5 q1703 q1107) q2277
   have q2279 := @RankCircuits.Cash.L.weaken ℝ _ q288 1 3 rfl (RankCircuits.Cash.L.refute _ _ q354)
   have q2280 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1702 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2281 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2282 := @RankCircuits.Cash.Proof.both ℝ _ q1703 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1241) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1702) q2275 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2280 q2281 q134
   have q2283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2282 q1223 q134
   have q2285 := fun (q2272 : RankCircuits.Cash.L.D q2273 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2278 q2279 (RankCircuits.Cash.L.negD _ _ _ q2283 q2272)
   have q2286 := @RankCircuits.Cash.L.unpackD ℝ q5 q2273 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2285)
   have q2287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q2288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1702) rfl
   have q2289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1241) rfl
   let q2290 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1702
   let q2291 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1241
   have q2292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2288 q2289 (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q2291)
   let q2293 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1106
   have q2294 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2290 q2291) q2293
   have q2295 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2292 q2287 q2294
   have q2296 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q1045))
   have q2297 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1506 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2298 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q1045) q1507 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1506) q1502 q2297
   have q2299 := RankCircuits.Cash.Proof.normNeg _ _ _ q1087 q1109
   have q2300 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1506) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1104)
   have q2301 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q2298 q2299 q2300
   have q2302 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q2301 q2296
   have q2303 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1506 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2304 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1506) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1104) q1507 q1111 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2303 q1105 q134
   have q2305 := RankCircuits.Cash.L.negD _ _ 4 q2304 (RankCircuits.Cash.L.packD _ _ q2302)
   have q2306 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1507 q1111) RankCircuits.Cash.Proof.Kind.eq q2305
   have q2307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20000, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1506) rfl
   have q2308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20000, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1104) (@Eq.refl Bool true)
   let q2309 := RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q1506
   let q2310 := RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q1104
   have q2311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2307 q2308 (@RankCircuits.Cash.Proof.aj ℝ q5 q2309 q2310)
   let q2312 := RankCircuits.Cash.Proof.node q2291 q2310
   have q2313 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2291 q2310) (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q2312)
   let q2314 := RankCircuits.Cash.Proof.node q2290 q2312
   have q2315 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2313 (@RankCircuits.Cash.Proof.aj ℝ q5 q2309 q2314)
   have q2316 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2309 q2314) q2293
   have q2317 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2315 q2316
   have q2318 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2286 q2295) (RankCircuits.Cash.Proof.heqMul _ _ _ q2306 q2311) q2317
   let q2319 := RankCircuits.Cash.Proof.node q2255 q2268
   let q2320 := RankCircuits.Cash.Proof.node q2319 q2312
   have q2321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2319 q2312) (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q2320)
   let q2322 := RankCircuits.Cash.Proof.node q2290 q2320
   have q2323 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2321 (@RankCircuits.Cash.Proof.aj ℝ q5 q2309 q2322)
   let q2324 := RankCircuits.Cash.Proof.node q2269 q2256
   let q2325 := RankCircuits.Cash.Proof.node q2293 q2324
   have q2326 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2309 q2322) q2325
   have q2327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2323 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2324 q2293) q2326
   have q2328 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2271 q2318 q2327
   have q2329 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1825 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2330 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1825 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2331 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1727)
   have q2332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2330 q2331
   have q2333 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1830 q1725 q1014 q2329 q2332
   have q2334 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1727 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2335 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1825) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1727) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1825) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1727) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2330 q2334 q134
   have q2336 := RankCircuits.Cash.L.negD _ _ 4 q2335 (RankCircuits.Cash.L.packD _ _ q2333)
   have q2337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1825) rfl
   have q2338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1727) rfl
   let q2339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1727
   have q2340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2337 q2338 (@RankCircuits.Cash.Proof.aj ℝ q5 q1826 q2339)
   have q2341 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2340 q2336
   have q2342 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1826 q2339) RankCircuits.Cash.Proof.Kind.eq q2341
   have q2343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1825) rfl
   have q2344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560000, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1727) rfl
   let q2345 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q1825
   let q2346 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q1727
   have q2347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2343 q2344 (@RankCircuits.Cash.Proof.aj ℝ q5 q2345 q2346)
   let q2348 := RankCircuits.Cash.Proof.node q2290 q2345
   let q2349 := RankCircuits.Cash.Proof.node q2320 q2346
   have q2350 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q2345) (@RankCircuits.Cash.Proof.aj ℝ q5 q2320 q2346) (@RankCircuits.Cash.Proof.aj ℝ q5 q2348 q2349)
   let q2351 := RankCircuits.Cash.Proof.node q2348 q2349
   have q2352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2350 (@RankCircuits.Cash.Proof.aj ℝ q5 q2309 q2351)
   have q2353 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2309 q2351) q2325
   have q2354 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2352 q2353
   have q2355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2328 (RankCircuits.Cash.Proof.heqMul _ _ _ q2342 q2347) q2354
   let q2357 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q39) 1 RankCircuits.Cash.Proof.eps
   let q2358 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q179 q1281) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2357)
   have q2359 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q39
   have q2360 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1280 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2361 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1280) q179 q1281 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q175 q2360 q134
   let q2362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2357
   have q2363 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2361 (@RankCircuits.Cash.Proof.azl ℝ q5 q2362)
   have q2364 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1276 q84 q2359 q41 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1281 q179) q2363
   have q2365 := @RankCircuits.Cash.L.weaken ℝ _ q39 1 3 rfl (RankCircuits.Cash.L.refute _ _ q206)
   have q2366 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2368 := @RankCircuits.Cash.Proof.both ℝ _ q179 q1281 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1280) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q177 q2367 q134
   have q2369 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2368 q2366 q134
   have q2371 := fun (q2356 : RankCircuits.Cash.L.D q2358 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2364 q2365 (RankCircuits.Cash.L.negD _ _ _ q2369 q2356)
   have q2372 := @RankCircuits.Cash.L.unpackD ℝ q5 q2358 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2371)
   have q2373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 79999999999996, 0⟩) (⟨79999999999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2357) rfl
   have q2374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 79999999999996, 0⟩) (⟨0, 79999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q2375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 79999999999996, 0⟩) (⟨0, 79999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1280) rfl
   let q2376 := RankCircuits.Cash.Proof.leaf ⟨0, 79999999999996, 0⟩ q174
   let q2377 := RankCircuits.Cash.Proof.leaf ⟨0, 79999999999996, 0⟩ q1280
   have q2378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2374 q2375 (@RankCircuits.Cash.Proof.aj ℝ q5 q2376 q2377)
   let q2379 := RankCircuits.Cash.Proof.leaf ⟨79999999999996, 0, 0⟩ q2357
   have q2380 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2376 q2377) q2379
   have q2381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2378 q2373 q2380
   have q2382 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2084 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2383 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2084 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2384 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1988)
   have q2385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2383 q2384
   have q2386 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2081 q1986 q376 q2382 q2385
   have q2387 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1988 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2388 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2084) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1988) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2084) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1988) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2383 q2387 q134
   have q2389 := RankCircuits.Cash.L.negD _ _ 4 q2388 (RankCircuits.Cash.L.packD _ _ q2386)
   have q2390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2084) rfl
   have q2391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1988) rfl
   let q2392 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1988
   have q2393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2390 q2391 (@RankCircuits.Cash.Proof.aj ℝ q5 q2085 q2392)
   have q2394 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2393 q2389
   have q2395 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2085 q2392) RankCircuits.Cash.Proof.Kind.eq q2394
   have q2396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2084) rfl
   have q2397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16384, 0, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1988) rfl
   let q2398 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q2084
   let q2399 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q1988
   have q2400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2396 q2397 (@RankCircuits.Cash.Proof.aj ℝ q5 q2398 q2399)
   have q2401 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2372 q2381) (RankCircuits.Cash.Proof.heqMul _ _ _ q2395 q2400) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q2379 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q2398 q2399 q2379 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2379 q2399) (@RankCircuits.Cash.Proof.aj ℝ _ q2398 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2402 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q682
   have q2403 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2404 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q231 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2405 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q682) 1 RankCircuits.Cash.Proof.eps
   let q2406 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2405
   have q2407 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2404 (@RankCircuits.Cash.Proof.azr ℝ q5 q2406)
   have q2408 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q29 q2402 q683 q2403 q2407
   have q2409 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2408)
   have q2410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192000000000, 0, 0⟩) (⟨8192000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2405) (@Eq.refl Bool true)
   have q2411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192000000000, 0, 0⟩) (⟨0, 16384000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q2412 := RankCircuits.Cash.Proof.leaf ⟨8192000000000, 0, 0⟩ q2405
   let q2413 := RankCircuits.Cash.Proof.leaf ⟨0, 16384000000000, 0⟩ q231
   have q2414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2410 q2411 (@RankCircuits.Cash.Proof.aj ℝ q5 q2412 q2413)
   have q2417 := fun (q2415 : RankCircuits.Cash.L.D q541 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q371 q424 q530 q535 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q5 q370) (RankCircuits.Cash.L.refute _ _ q520)
     (RankCircuits.Cash.L.packD _ _ q528) (@RankCircuits.Cash.L.negD ℝ _ q541 _ 1 q538 q2415) rfl
   have q2418 := RankCircuits.Cash.L.negD _ _ _ q538 (RankCircuits.Cash.L.refute _ _ q2417)
   have q2419 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1485 q534) RankCircuits.Cash.Proof.Kind.ge q2418
   have q2420 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2409 q2414) q2419 (@RankCircuits.Cash.Proof.left0 ℝ _ q2412 q2413 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1485 q534 q2412 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q2412 q534) (@RankCircuits.Cash.Proof.aj ℝ _ q1485 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2413))
   let q2421 := RankCircuits.Cash.Proof.node q2377 q1485
   have q2422 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2377 q1485) (@RankCircuits.Cash.Proof.aj ℝ q5 q2376 q2421)
   let q2423 := RankCircuits.Cash.Proof.node q2379 q2399
   let q2424 := RankCircuits.Cash.Proof.node q2412 q534
   let q2425 := RankCircuits.Cash.Proof.node q2423 q2424
   have q2426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2423 q2424) (@RankCircuits.Cash.Proof.aj ℝ q5 q2398 q2425)
   let q2427 := RankCircuits.Cash.Proof.node q2376 q2421
   let q2428 := RankCircuits.Cash.Proof.node q2398 q2425
   have q2429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2422 q2426 (@RankCircuits.Cash.Proof.aj ℝ q5 q2427 q2428)
   have q2430 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2427 q2428) q2413
   have q2431 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2429 q2430
   have q2432 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2401 q2420 q2431
   let q2433 := RankCircuits.Cash.Proof.node q1485 q2309
   have q2434 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2309 q1485) (@RankCircuits.Cash.Proof.aj ℝ q5 q2377 q2433)
   let q2435 := RankCircuits.Cash.Proof.node q2377 q2433
   have q2436 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2434 (@RankCircuits.Cash.Proof.aj ℝ q5 q2376 q2435)
   let q2437 := RankCircuits.Cash.Proof.node q2349 q2425
   have q2438 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2349 q2425) (@RankCircuits.Cash.Proof.aj ℝ q5 q2398 q2437)
   let q2439 := RankCircuits.Cash.Proof.node q2398 q2437
   have q2440 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2438 (@RankCircuits.Cash.Proof.aj ℝ q5 q2348 q2439)
   let q2441 := RankCircuits.Cash.Proof.node q2376 q2435
   let q2442 := RankCircuits.Cash.Proof.node q2348 q2439
   have q2443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2436 q2440 (@RankCircuits.Cash.Proof.aj ℝ q5 q2441 q2442)
   let q2444 := RankCircuits.Cash.Proof.node q2256 q2413
   have q2445 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2256 q2413) (@RankCircuits.Cash.Proof.aj ℝ q5 q2269 q2444)
   let q2446 := RankCircuits.Cash.Proof.node q2269 q2444
   have q2447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2445 (@RankCircuits.Cash.Proof.aj ℝ q5 q2293 q2446)
   have q2448 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2441 q2442) (RankCircuits.Cash.Proof.node q2293 q2446)
   have q2449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2443 q2447 q2448
   have q2450 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2355 q2432 q2449
   have q2451 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2084 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
   have q2452 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q2084) q2121 q2398 RankCircuits.Cash.Proof.z q2121 q2451 (@RankCircuits.Cash.Proof.azl ℝ q5 q2121)
   have q2453 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2452 (@RankCircuits.Cash.Proof.aj ℝ q5 q2121 q2224)
   let q2454 := RankCircuits.Cash.Proof.node q2121 q2224
   have q2455 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2453 (@RankCircuits.Cash.Proof.aj ℝ q5 q2454 q2437)
   let q2456 := RankCircuits.Cash.Proof.node q2345 q2206
   have q2457 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2206 q2345) (@RankCircuits.Cash.Proof.aj ℝ q5 q2456 q2144)
   let q2458 := RankCircuits.Cash.Proof.node q2456 q2144
   have q2459 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2457 (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q2458)
   let q2460 := RankCircuits.Cash.Proof.node q2290 q2458
   let q2461 := RankCircuits.Cash.Proof.node q2454 q2437
   have q2462 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2459 q2455 (@RankCircuits.Cash.Proof.aj ℝ q5 q2460 q2461)
   let q2463 := RankCircuits.Cash.Proof.node q2231 q2377
   let q2464 := RankCircuits.Cash.Proof.node q2184 q2433
   have q2465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2231 q2377) (@RankCircuits.Cash.Proof.aj ℝ q5 q2184 q2433) (@RankCircuits.Cash.Proof.aj ℝ q5 q2463 q2464)
   let q2466 := RankCircuits.Cash.Proof.node q2463 q2464
   have q2467 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2465 (@RankCircuits.Cash.Proof.aj ℝ q5 q2376 q2466)
   have q2468 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2376 q2466) (RankCircuits.Cash.Proof.node q2460 q2461)
   have q2469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2467 q2462 q2468
   have q2470 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨1024, 0, 0⟩) (⟨0, 128, 0⟩) (⟨896, 0, 0⟩) rfl
   let q2471 := RankCircuits.Cash.Proof.node q2256 q2219
   have q2472 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2219 q2256) (@RankCircuits.Cash.Proof.aj ℝ q5 q2119 q2471)
   let q2473 := RankCircuits.Cash.Proof.node q2119 q2471
   have q2474 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2472 (@RankCircuits.Cash.Proof.aj ℝ q5 q2473 q2413)
   have q2475 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2179 q2269) (RankCircuits.Cash.Proof.node q2473 q2413)
   have q2476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2179 q2269) q2474 q2475
   have q2477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2470 q2476 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2478 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2469 q2477 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2479 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2244 q2450 q2478
   let q2480 := RankCircuits.Cash.Proof.node q1979 q2377
   have q2481 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1979 q2377) (@RankCircuits.Cash.Proof.aj ℝ q5 q2231 q2480)
   let q2482 := RankCircuits.Cash.Proof.node q2231 q2480
   have q2483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2481 (@RankCircuits.Cash.Proof.aj ℝ q5 q1958 q2482)
   let q2484 := RankCircuits.Cash.Proof.node q2184 q1785
   let q2485 := RankCircuits.Cash.Proof.node q2433 q1882
   have q2486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1785 q2184) (@RankCircuits.Cash.Proof.ajs ℝ q5 q1882 q2433) (@RankCircuits.Cash.Proof.aj ℝ q5 q2484 q2485)
   let q2487 := RankCircuits.Cash.Proof.node q1958 q2482
   let q2488 := RankCircuits.Cash.Proof.node q2484 q2485
   have q2489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2483 q2486 (@RankCircuits.Cash.Proof.aj ℝ q5 q2487 q2488)
   have q2490 := @RankCircuits.Cash.Proof.aj ℝ q5 q2376 (RankCircuits.Cash.Proof.node q2487 q2488)
   have q2491 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2489 q2490
   have q2492 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1825 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
   have q2493 := @RankCircuits.Cash.Proof.left0 ℝ _ q1843 q1860 q2345 RankCircuits.Cash.Proof.z q1860 q2492 (@RankCircuits.Cash.Proof.azl ℝ q5 q1860)
   have q2494 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1867 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q2495 := @RankCircuits.Cash.Proof.left0 ℝ _ q1883 q1901 q2206 RankCircuits.Cash.Proof.z q1901 q2494 (@RankCircuits.Cash.Proof.azl ℝ q5 q1901)
   let q2496 := RankCircuits.Cash.Proof.node q1860 q1901
   have q2497 := @RankCircuits.Cash.Proof.both ℝ _ q1905 q1906 q2345 q2206 q1860 q1901 q2496 q2493 q2495 (@RankCircuits.Cash.Proof.aj ℝ q5 q1860 q1901)
   have q2498 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2497 (@RankCircuits.Cash.Proof.aj ℝ q5 q2496 q1931)
   have q2499 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2008 (⟨327680000, 0, 0⟩) (⟨0, 327680000, 0⟩) rfl
   have q2500 := @RankCircuits.Cash.Proof.left1 ℝ _ q1998 q2015 q2144 RankCircuits.Cash.Proof.z q1998 q2499 (@RankCircuits.Cash.Proof.azr ℝ q5 q1998)
   let q2501 := RankCircuits.Cash.Proof.node q2496 q1931
   have q2502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2498 q2500 (@RankCircuits.Cash.Proof.aj ℝ q5 q2501 q1998)
   have q2503 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1702 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q2504 := @RankCircuits.Cash.Proof.left0 ℝ _ q1709 q1793 q2290 RankCircuits.Cash.Proof.z q1793 q2503 (@RankCircuits.Cash.Proof.azl ℝ q5 q1793)
   have q2505 := @RankCircuits.Cash.Proof.left1 ℝ _ q1691 q1805 q2290 q1793 (RankCircuits.Cash.Proof.node q1691 q1793) q2504 (@RankCircuits.Cash.Proof.aj ℝ q5 q1691 q1793)
   let q2506 := RankCircuits.Cash.Proof.node q2501 q1998
   have q2507 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1691 q1793) q2506
   have q2508 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2505 q2502 q2507
   have q2509 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1699 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q2510 := @RankCircuits.Cash.Proof.right0 ℝ _ q2207 q2218 q1710 RankCircuits.Cash.Proof.z q2218 q2509 (@RankCircuits.Cash.Proof.azl ℝ q5 q2218)
   have q2511 := @RankCircuits.Cash.Proof.right1 ℝ _ q2182 q2222 q1710 q2218 (RankCircuits.Cash.Proof.node q2182 q2218) q2510 (@RankCircuits.Cash.Proof.aj ℝ q5 q2182 q2218)
   have q2512 := @RankCircuits.Cash.Proof.aj ℝ q5 q2121 (RankCircuits.Cash.Proof.node q2182 q2218)
   have q2513 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2511 q2512
   have q2514 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1727 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
   have q2515 := @RankCircuits.Cash.Proof.right1 ℝ _ q2320 q2346 q1738 RankCircuits.Cash.Proof.z q2320 q2514 (@RankCircuits.Cash.Proof.azr ℝ q5 q2320)
   have q2516 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1988 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
   have q2517 := @RankCircuits.Cash.Proof.right1 ℝ _ q2379 q2399 q1999 RankCircuits.Cash.Proof.z q2379 q2516 (@RankCircuits.Cash.Proof.azr ℝ q5 q2379)
   let q2518 := RankCircuits.Cash.Proof.node q2379 q2424
   have q2519 := @RankCircuits.Cash.Proof.right0 ℝ _ q2423 q2424 q1999 q2379 q2518 q2517 (@RankCircuits.Cash.Proof.aj ℝ q5 q2379 q2424)
   have q2520 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2515 q2519 (@RankCircuits.Cash.Proof.aj ℝ q5 q2320 q2518)
   have q2521 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2513 q2520 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2522 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2508 q2521 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2491 q2522 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2524 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 3968, 0⟩) (⟨896, 0, 0⟩) (⟨0, 3072, 0⟩) rfl
   let q2525 := RankCircuits.Cash.Proof.leaf ⟨0, 3072, 0⟩ q1106
   have q2526 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2524 (@RankCircuits.Cash.Proof.aj ℝ q5 q2525 q1750)
   let q2527 := RankCircuits.Cash.Proof.node q2525 q1750
   have q2528 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2526 (@RankCircuits.Cash.Proof.aj ℝ q5 q1932 q2527)
   have q2529 := @RankCircuits.Cash.Proof.aj ℝ q5 q2068 (RankCircuits.Cash.Proof.node q1932 q2527)
   have q2530 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2528 q2529
   let q2531 := RankCircuits.Cash.Proof.node q2072 q2179
   let q2532 := RankCircuits.Cash.Proof.node q2269 q2016
   have q2533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2072 q2179) (@RankCircuits.Cash.Proof.ajs ℝ q5 q2016 q2269) (@RankCircuits.Cash.Proof.aj ℝ q5 q2531 q2532)
   let q2534 := RankCircuits.Cash.Proof.node q2531 q2532
   have q2535 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2533 (@RankCircuits.Cash.Proof.aj ℝ q5 q1759 q2534)
   let q2536 := RankCircuits.Cash.Proof.node q1845 q2119
   have q2537 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1845 q2119) (@RankCircuits.Cash.Proof.aj ℝ q5 q2536 q2471)
   let q2538 := RankCircuits.Cash.Proof.node q2536 q2471
   have q2539 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2537 (@RankCircuits.Cash.Proof.aj ℝ q5 q2538 q2413)
   have q2540 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1759 q2534) (RankCircuits.Cash.Proof.node q2538 q2413)
   have q2541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2535 q2539 q2540
   have q2542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2530 q2541 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2523 q2542 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2544 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2080 q2479 q2543
   have q2545 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨1039999999999948, 0, 0⟩) (⟨0, 79999999999996, 0⟩) (⟨959999999999952, 0, 0⟩) rfl
   let q2546 := RankCircuits.Cash.Proof.leaf ⟨959999999999952, 0, 0⟩ q174
   have q2547 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2545 (@RankCircuits.Cash.Proof.aj ℝ q5 q2546 q907)
   let q2548 := RankCircuits.Cash.Proof.node q2546 q907
   have q2549 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2547 (@RankCircuits.Cash.Proof.aj ℝ q5 q833 q2548)
   let q2550 := RankCircuits.Cash.Proof.node q833 q2548
   have q2551 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2549 (@RankCircuits.Cash.Proof.aj ℝ q5 q1620 q2550)
   have q2552 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q975 (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
   have q2553 := @RankCircuits.Cash.Proof.left0 ℝ _ q1168 q1206 q1958 RankCircuits.Cash.Proof.z q1206 q2552 (@RankCircuits.Cash.Proof.azl ℝ q5 q1206)
   have q2554 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1213 (⟨0, 32768, 0⟩) (⟨32768, 0, 0⟩) rfl
   have q2555 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1265 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q2556 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1280 (⟨79999999999996, 0, 0⟩) (⟨0, 79999999999996, 0⟩) rfl
   have q2557 := @RankCircuits.Cash.Proof.both ℝ _ q1272 q1287 q1979 q2377 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2555 q2556 q134
   have q2558 := @RankCircuits.Cash.Proof.both ℝ _ q1235 q1625 q2231 q2480 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2554 q2557 q134
   have q2559 := @RankCircuits.Cash.Proof.both ℝ _ q1630 q1632 q1958 q2482 q1206 RankCircuits.Cash.Proof.z q1206 q2553 q2558 (@RankCircuits.Cash.Proof.azr ℝ q5 q1206)
   have q2560 := @RankCircuits.Cash.Proof.left1 ℝ _ q1234 q1634 q2487 q1206 (RankCircuits.Cash.Proof.node q1234 q1206) q2559 (@RankCircuits.Cash.Proof.aj ℝ q5 q1234 q1206)
   have q2561 := @RankCircuits.Cash.Proof.left1 ℝ _ q1493 q539 q1485 RankCircuits.Cash.Proof.z q1493 q536 (@RankCircuits.Cash.Proof.azr ℝ q5 q1493)
   have q2562 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1506 (⟨20000, 0, 0⟩) (⟨0, 20000, 0⟩) rfl
   have q2563 := @RankCircuits.Cash.Proof.both ℝ _ q1494 q1513 q1485 q2309 q1493 RankCircuits.Cash.Proof.z q1493 q2561 q2562 (@RankCircuits.Cash.Proof.azr ℝ q5 q1493)
   have q2564 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1530 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q2565 := @RankCircuits.Cash.Proof.left0 ℝ _ q1537 q1550 q1882 RankCircuits.Cash.Proof.z q1550 q2564 (@RankCircuits.Cash.Proof.azl ℝ q5 q1550)
   let q2566 := RankCircuits.Cash.Proof.node q1493 q1550
   have q2567 := @RankCircuits.Cash.Proof.both ℝ _ q1516 q1554 q2433 q1882 q1493 q1550 q2566 q2563 q2565 (@RankCircuits.Cash.Proof.aj ℝ q5 q1493 q1550)
   have q2568 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1348 (⟨512000000000, 0, 0⟩) (⟨0, 512000000000, 0⟩) rfl
   have q2569 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1379 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
   have q2570 := @RankCircuits.Cash.Proof.left0 ℝ _ q1386 q1411 q1785 RankCircuits.Cash.Proof.z q1411 q2569 (@RankCircuits.Cash.Proof.azl ℝ q5 q1411)
   have q2571 := @RankCircuits.Cash.Proof.both ℝ _ q1369 (RankCircuits.Cash.Proof.node q1386 q1411) q2184 q1785 RankCircuits.Cash.Proof.z q1411 q1411 q2568 q2570 (@RankCircuits.Cash.Proof.azl ℝ q5 q1411)
   have q2572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2571 q2567 (@RankCircuits.Cash.Proof.aj ℝ q5 q1411 q2566)
   have q2573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2560 q2572 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2551 q2573 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2575 := @RankCircuits.Cash.Proof.right1 ℝ _ q1791 q1484 q1489 RankCircuits.Cash.Proof.z q1791 q1481 (@RankCircuits.Cash.Proof.azr ℝ q5 q1791)
   have q2576 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q726 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have q2577 := @RankCircuits.Cash.Proof.both ℝ _ q1489 q737 q1792 q1786 q1791 RankCircuits.Cash.Proof.z q1791 q2575 q2576 (@RankCircuits.Cash.Proof.azr ℝ q5 q1791)
   let q2578 := RankCircuits.Cash.Proof.node q1691 q1791
   have q2579 := @RankCircuits.Cash.Proof.right1 ℝ _ q1691 q1793 (RankCircuits.Cash.Proof.node q1489 q737) q1791 q2578 q2577 (@RankCircuits.Cash.Proof.aj ℝ q5 q1691 q1791)
   have q2580 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q1691 q1793) q2506 (RankCircuits.Cash.Proof.node q1489 q737) q2578 (RankCircuits.Cash.Proof.node q2578 q2506) q2579
     (@RankCircuits.Cash.Proof.aj ℝ q5 q2578 q2506)
   have q2581 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1262 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q2582 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q746 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
   have q2583 := @RankCircuits.Cash.Proof.both ℝ _ q1273 q757 q2255 q2268 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2581 q2582 q134
   have q2584 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1241 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q2585 := @RankCircuits.Cash.Proof.right0 ℝ _ q2291 q2310 q1251 RankCircuits.Cash.Proof.z q2310 q2584 (@RankCircuits.Cash.Proof.azl ℝ q5 q2310)
   have q2586 := @RankCircuits.Cash.Proof.both ℝ _ q1639 q1251 q2319 q2312 RankCircuits.Cash.Proof.z q2310 q2310 q2583 q2585 (@RankCircuits.Cash.Proof.azl ℝ q5 q2310)
   let q2587 := RankCircuits.Cash.Proof.node q2310 q2518
   have q2588 := @RankCircuits.Cash.Proof.right0 ℝ _ q2320 q2518 q1641 q2310 q2587 q2586 (@RankCircuits.Cash.Proof.aj ℝ q5 q2310 q2518)
   have q2589 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1292 (⟨0, 1024000000000, 0⟩) (⟨1024000000000, 0, 0⟩) rfl
   have q2590 := @RankCircuits.Cash.Proof.right1 ℝ _ q2182 q2218 q1308 RankCircuits.Cash.Proof.z q2182 q2589 (@RankCircuits.Cash.Proof.azr ℝ q5 q2182)
   let q2591 := RankCircuits.Cash.Proof.node q2121 q2182
   have q2592 := @RankCircuits.Cash.Proof.right1 ℝ _ q2121 (RankCircuits.Cash.Proof.node q2182 q2218) q1308 q2182 q2591 q2590 (@RankCircuits.Cash.Proof.aj ℝ q5 q2121 q2182)
   have q2593 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2592 q2588 (@RankCircuits.Cash.Proof.aj ℝ q5 q2591 q2587)
   have q2594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2580 q2593 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2574 q2594 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2596 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨32768, 0, 0⟩) (⟨0, 3072, 0⟩) (⟨29696, 0, 0⟩) rfl
   let q2597 := RankCircuits.Cash.Proof.leaf ⟨29696, 0, 0⟩ q1106
   have q2598 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2596 (@RankCircuits.Cash.Proof.aj ℝ q5 q2597 q1750)
   let q2599 := RankCircuits.Cash.Proof.node q2597 q1750
   have q2600 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2598 (@RankCircuits.Cash.Proof.aj ℝ q5 q1663 q2599)
   let q2601 := RankCircuits.Cash.Proof.node q1663 q2599
   have q2602 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2600 (@RankCircuits.Cash.Proof.aj ℝ q5 q1932 q2601)
   have q2603 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q850 (⟨0, 1279999999999936, 0⟩) (⟨32, 0, 0⟩) (⟨0, 1279999999999904, 0⟩) rfl
   let q2604 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999904, 0⟩ q850
   have q2605 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2603 (@RankCircuits.Cash.Proof.aj ℝ q5 q2604 q1288)
   let q2606 := RankCircuits.Cash.Proof.node q2604 q1288
   let q2607 := RankCircuits.Cash.Proof.node q1902 q1191
   have q2608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2605 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1191 q1902) (@RankCircuits.Cash.Proof.aj ℝ q5 q2606 q2607)
   let q2609 := RankCircuits.Cash.Proof.node q2606 q2607
   let q2610 := RankCircuits.Cash.Proof.node q1932 q2601
   have q2611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2608 q2602 (@RankCircuits.Cash.Proof.aj ℝ q5 q2609 q2610)
   have q2612 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 1331200000, 0⟩) (⟨0, 12800000, 0⟩) (⟨0, 1344000000, 0⟩) rfl
   let q2613 := RankCircuits.Cash.Proof.leaf ⟨0, 1344000000, 0⟩ q980
   have q2614 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2612 (@RankCircuits.Cash.Proof.aj ℝ q5 q2613 q2179)
   let q2615 := RankCircuits.Cash.Proof.node q2613 q2179
   have q2616 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2614 (@RankCircuits.Cash.Proof.aj ℝ q5 q1646 q2615)
   let q2617 := RankCircuits.Cash.Proof.node q2269 q1514
   have q2618 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1514 q2269) (@RankCircuits.Cash.Proof.aj ℝ q5 q2617 q2016)
   let q2619 := RankCircuits.Cash.Proof.node q2617 q2016
   have q2620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2618 (@RankCircuits.Cash.Proof.aj ℝ q5 q2619 q1459)
   let q2621 := RankCircuits.Cash.Proof.node q1646 q2615
   let q2622 := RankCircuits.Cash.Proof.node q2619 q1459
   have q2623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2616 q2620 (@RankCircuits.Cash.Proof.aj ℝ q5 q2621 q2622)
   have q2624 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1759
   let q2625 := RankCircuits.Cash.Proof.node q2621 q2622
   have q2626 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1759) q2625
   have q2627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2624 q2623 q2626
   have q2628 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 1568000000000, 0⟩) (⟨0, 16384000000000, 0⟩) (⟨0, 17952000000000, 0⟩) rfl
   let q2629 := RankCircuits.Cash.Proof.leaf ⟨0, 17952000000000, 0⟩ q231
   have q2630 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2628 (@RankCircuits.Cash.Proof.aj ℝ q5 q846 q2629)
   let q2631 := RankCircuits.Cash.Proof.node q846 q2629
   have q2632 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2630 (@RankCircuits.Cash.Proof.aj ℝ q5 q2631 q1566)
   let q2633 := RankCircuits.Cash.Proof.node q2631 q1566
   have q2634 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2632 (@RankCircuits.Cash.Proof.aj ℝ q5 q2538 q2633)
   have q2635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2627 q2634 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2636 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2611 q2635 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2595 q2636 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2638 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1672 q2544 q2637
   let q2639 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 24 RankCircuits.Cash.Proof.eps)
   have q2640 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2639
   let q2641 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 48 RankCircuits.Cash.Proof.eps)
   have q2642 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2641
   let q2643 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2639) 1 RankCircuits.Cash.Proof.eps
   have q2644 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2643 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2645 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2643 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2646 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2641) 1 RankCircuits.Cash.Proof.eps
   let q2647 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2646
   have q2648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2645 (@RankCircuits.Cash.Proof.azr ℝ q5 q2647)
   have q2649 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2640 q2642 q1068 q2644 q2648
   have q2650 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2649)
   have q2651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40960000, 0, 0⟩) (⟨40960000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2646) (@Eq.refl Bool true)
   have q2652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40960000, 0, 0⟩) (⟨0, 81920000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2643) (@Eq.refl Bool true)
   let q2653 := RankCircuits.Cash.Proof.leaf ⟨40960000, 0, 0⟩ q2646
   let q2654 := RankCircuits.Cash.Proof.leaf ⟨0, 81920000, 0⟩ q2643
   have q2655 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2651 q2652 (@RankCircuits.Cash.Proof.aj ℝ q5 q2653 q2654)
   have q2656 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q884 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2657 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2658 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q884) q851 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q884) RankCircuits.Cash.Proof.z q851 q2657 (@RankCircuits.Cash.Proof.azl ℝ q5 q851)
   have q2659 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q889 q853 q73 q2656 q2658
   have q2660 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2657 q860 q134
   have q2661 := RankCircuits.Cash.L.negD _ _ 4 q2660 (RankCircuits.Cash.L.packD _ _ q2659)
   have q2662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   have q2663 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   have q2664 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2662 q2663 (@RankCircuits.Cash.Proof.aj ℝ _ q891 _)
   have q2665 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2664 q2661
   have q2666 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q891 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q850)) RankCircuits.Cash.Proof.Kind.eq q2665
   have q2667 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559999999999808, 0⟩) (⟨0, 2559999999999808, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   have q2668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2559999999999808, 0⟩) (⟨1279999999999904, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   have q2669 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2667 q2668 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2670 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q51
   let q2671 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q51) 1 RankCircuits.Cash.Proof.eps
   have q2672 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2671 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2673 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2671 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2674 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1277)
   have q2675 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2673 q2674
   have q2676 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2670 q1275 q49 q2672 q2675
   have q2677 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2676)
   have q2678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159999999999992, 0, 0⟩) (⟨159999999999992, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1277) rfl
   have q2679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159999999999992, 0, 0⟩) (⟨0, 319999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2671) (@Eq.refl Bool true)
   let q2680 := RankCircuits.Cash.Proof.leaf ⟨159999999999992, 0, 0⟩ q1277
   let q2681 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999984, 0⟩ q2671
   have q2682 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2678 q2679 (@RankCircuits.Cash.Proof.aj ℝ q5 q2680 q2681)
   have q2683 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2666 q2669) (RankCircuits.Cash.Proof.heqMul _ _ _ q2677 q2682) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q2680 q2681 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2680) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2681)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2684 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1279999999999904, 0, 0⟩ q850) q2680
   let q2685 := RankCircuits.Cash.Proof.node q2653 q2684
   have q2686 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2653 q2684) (@RankCircuits.Cash.Proof.aj ℝ q5 q2685 q2654)
   let q2687 := RankCircuits.Cash.Proof.node q2685 q2654
   have q2688 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2686 (@RankCircuits.Cash.Proof.aj ℝ q5 q2687 q2681)
   let q2689 := RankCircuits.Cash.Proof.leaf ⟨0, 2559999999999808, 0⟩ q884
   have q2690 := @RankCircuits.Cash.Proof.aj ℝ q5 q2689 (RankCircuits.Cash.Proof.node q2687 q2681)
   have q2691 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2688 q2690
   have q2692 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2650 q2655) q2683 q2691
   have q2693 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2129 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2694 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2129 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2695 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2643)
   have q2696 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2694 q2695
   have q2697 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2126 q2640 q1066 q2693 q2696
   have q2698 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2643 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2699 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2129) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2643) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2129) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2643) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2694 q2698 q134
   have q2700 := RankCircuits.Cash.L.negD _ _ 4 q2699 (RankCircuits.Cash.L.packD _ _ q2697)
   have q2701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   have q2702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2643) rfl
   let q2703 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2643
   have q2704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2701 q2702 (@RankCircuits.Cash.Proof.aj ℝ q5 q2130 q2703)
   have q2705 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2704 q2700
   have q2706 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2130 q2703) RankCircuits.Cash.Proof.Kind.eq q2705
   have q2707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163840000, 0⟩) (⟨0, 163840000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   have q2708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 163840000, 0⟩) (⟨81920000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2643) rfl
   let q2709 := RankCircuits.Cash.Proof.leaf ⟨0, 163840000, 0⟩ q2129
   let q2710 := RankCircuits.Cash.Proof.leaf ⟨81920000, 0, 0⟩ q2643
   have q2711 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2707 q2708 (@RankCircuits.Cash.Proof.aj ℝ q5 q2709 q2710)
   have q2712 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q31
   have q2713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2712 rfl
   have q2714 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1417 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2715 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1417 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2716 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1891)
   have q2717 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2715 q2716
   have q2718 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1423 q1886 q2713 q2714 q2717
   have q2719 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1891 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2720 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1417) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1891) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1417) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1891) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2715 q2719 q134
   have q2721 := RankCircuits.Cash.L.negD _ _ 4 q2720 (RankCircuits.Cash.L.packD _ _ q2718)
   have q2722 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1417) rfl
   have q2723 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1891) rfl
   let q2724 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1891
   have q2725 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2722 q2723 (@RankCircuits.Cash.Proof.aj ℝ q5 q1427 q2724)
   have q2726 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2725 q2721
   have q2727 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1427 q2724) RankCircuits.Cash.Proof.Kind.eq q2726
   have q2728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1417) rfl
   have q2729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1891) rfl
   let q2730 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1417
   let q2731 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1891
   have q2732 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2728 q2729 (@RankCircuits.Cash.Proof.aj ℝ q5 q2730 q2731)
   have q2733 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2706 q2711) (RankCircuits.Cash.Proof.heqMul _ _ _ q2727 q2732) (@RankCircuits.Cash.Proof.both ℝ _ q2709 q2710 q2730 q2731 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q2709 q2730) (@RankCircuits.Cash.Proof.aj ℝ _ q2710 q2731) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2735 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1025) 1 RankCircuits.Cash.Proof.eps
   let q2736 := RankCircuits.Cash.Proof.node q1731 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2735) q988)
   have q2737 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1025
   have q2738 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1730 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2739 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2735
   have q2740 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q990 (@RankCircuits.Cash.Proof.azr ℝ q5 q2739)
   have q2741 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2738 q2740 (@RankCircuits.Cash.Proof.azl ℝ q5 q2739)
   have q2742 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1726 q984 q2737 q1023 (@RankCircuits.Cash.Proof.aj ℝ q5 q1731 q988) q2741
   have q2743 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1730 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2744 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2735 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2745 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q980 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2744 q2745 q134
   have q2747 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2743 q2746 q134
   have q2749 := fun (q2734 : RankCircuits.Cash.L.D q2736 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2742 (RankCircuits.Cash.L.refute _ _ q1138) (RankCircuits.Cash.L.negD _ _ _ q2747 q2734)
   have q2750 := @RankCircuits.Cash.L.unpackD ℝ q5 q2736 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2749)
   have q2751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1730) rfl
   have q2752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2735) rfl
   have q2753 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q2754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2752 q2753 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q2755 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q1730
   let q2756 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q2735
   let q2757 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q980
   have q2758 := @RankCircuits.Cash.Proof.aj ℝ q5 q2755 (RankCircuits.Cash.Proof.node q2756 q2757)
   have q2759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2751 q2754 q2758
   have q2760 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2733 (RankCircuits.Cash.Proof.heqMul _ _ _ q2750 q2759) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q2755 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q2730 q2709 q2755 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q2709 q2755) (@RankCircuits.Cash.Proof.aj ℝ _ q2730 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q2756 q2757 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q2756) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2757)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2762 := RankCircuits.Cash.Proof.node q534 (RankCircuits.Cash.Proof.node q1191 q580)
   have q2763 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2764 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q575
   have q2765 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2763 (@RankCircuits.Cash.Proof.azl ℝ q5 q2764)
   have q2766 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q2765 (@RankCircuits.Cash.Proof.azl ℝ q5 q2764)
   have q2767 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1186 q371 q572 q258 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1191 q534) q2766
   have q2768 := @RankCircuits.Cash.L.weaken ℝ _ q256 1 3 rfl (RankCircuits.Cash.L.refute _ _ q546)
   have q2770 := fun (q2761 : RankCircuits.Cash.L.D q2762 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2767 q2768 (@RankCircuits.Cash.L.negD ℝ _ q2762 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ q534 _ q540 _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q533 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q1191 q580 _ q2764 _ _ _ q1194 q576 q134) q134) q2761)
   have q2771 := @RankCircuits.Cash.L.unpackD ℝ q5 q2762 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2770)
   have q2772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q533) rfl
   have q2773 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1190) rfl
   have q2774 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q575) (@Eq.refl Bool true)
   let q2775 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1190
   have q2776 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2773 q2774 (@RankCircuits.Cash.Proof.aj ℝ q5 q2775 q2764)
   have q2777 := @RankCircuits.Cash.Proof.aj ℝ q5 q540 (RankCircuits.Cash.Proof.node q2775 q2764)
   have q2778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2772 q2776 q2777
   let q2779 := RankCircuits.Cash.Proof.node q2709 q540
   have q2780 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2709 q540) (@RankCircuits.Cash.Proof.aj ℝ q5 q2755 q2779)
   let q2781 := RankCircuits.Cash.Proof.node q2755 q2779
   have q2782 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2780 (@RankCircuits.Cash.Proof.aj ℝ q5 q2730 q2781)
   let q2783 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2710 q2731) q2756
   let q2784 := RankCircuits.Cash.Proof.node q2783 q2775
   let q2785 := RankCircuits.Cash.Proof.node q2757 q2764
   have q2786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2783 q2775) (@RankCircuits.Cash.Proof.aj ℝ q5 q2757 q2764) (@RankCircuits.Cash.Proof.aj ℝ q5 q2784 q2785)
   have q2787 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2730 q2781) (RankCircuits.Cash.Proof.node q2784 q2785)
   have q2788 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2782 q2786 q2787
   have q2789 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2760 (RankCircuits.Cash.Proof.heqMul _ _ _ q2771 q2778) q2788
   let q2791 := RankCircuits.Cash.Proof.pre (Real.log q244) 1 RankCircuits.Cash.Proof.eps
   let q2792 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2791
   let q2793 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)
   let q2794 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2793) 1 RankCircuits.Cash.Proof.eps
   let q2795 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2794
   let q2796 := RankCircuits.Cash.Proof.node q2792 q2795
   have q2797 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2793
   have q2798 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q1438
   have q2799 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2798 q1434
   have q2800 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q2799 q167 q1425
   have q2801 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2800 q2713
   have q2802 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2801 q1890
   have q2803 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q31
   have q2804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2803 rfl
   have q2805 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2802 q2804
   have q2806 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q245 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2807 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q244) q2806
   have q2808 := @RankCircuits.Cash.Proof.aj ℝ q5 q2793 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q245)
   have q2809 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q2805 q2807 q2808
   have q2810 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q2809 (Stage.cast_d p)
   have q2811 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q244)
   have q2812 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q244) q2811
   have q2813 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2814 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2813 (@RankCircuits.Cash.Proof.azr ℝ q5 q2793)
   have q2815 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2791 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2816 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2794
   have q2817 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2815 (@RankCircuits.Cash.Proof.azl ℝ q5 q2816)
   let q2818 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
   have q2819 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2791 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2820 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2794 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2821 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2819 q2820 q134
   have q2823 := fun (q2790 : RankCircuits.Cash.L.D q2796 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q2797 q2812 q2814 q2817 _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q5 q2793) (@RankCircuits.Cash.L.topD ℝ q5 q2818)
     (RankCircuits.Cash.L.packD _ _ q2810) (RankCircuits.Cash.L.negD _ _ _ q2821 q2790) (@Eq.refl Bool true)
   have q2824 := @RankCircuits.Cash.L.unpackD ℝ q5 q2796 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2823)
   have q2825 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2791) rfl
   have q2826 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2794) rfl
   have q2827 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2825 q2826 (@RankCircuits.Cash.Proof.aj ℝ _ _ q2816)
   let q2829 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q247) 1 RankCircuits.Cash.Proof.eps
   let q2830 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2829
   let q2831 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q245
   let q2832 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2831) 1 RankCircuits.Cash.Proof.eps
   let q2833 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2832
   let q2834 := RankCircuits.Cash.Proof.node q2830 (RankCircuits.Cash.Proof.node q2833 q236)
   have q2835 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2831
   have q2836 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q247
   have q2837 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2835 q29 q2836 q589 (@RankCircuits.Cash.Proof.aj ℝ _ _ q641) (@RankCircuits.Cash.Proof.left1 ℝ _ q2830 _ _ _ q2830 (@RankCircuits.Cash.Proof.both ℝ _ q2833 q236 _ q641 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q2832 _ _ (@Eq.refl Bool true)) q232 q134) (@RankCircuits.Cash.Proof.azr ℝ _ q2830))
   have q2838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q246) rfl
   let q2840 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
   have q2841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q588 rfl
   have q2847 := fun (q2845 : RankCircuits.Cash.L.D q1885 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2713 _ _ _ (RankCircuits.Cash.L.refute _ _ q1444) (RankCircuits.Cash.L.refute _ _ q1444) q2845 rfl
   have q2849 := fun (q2844 : RankCircuits.Cash.L.D q1887 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1890 _ _ _ (RankCircuits.Cash.L.refute _ _ q2847) (RankCircuits.Cash.L.refute _ _ q2847) q2844 rfl
   have q2851 := fun (q2843 : RankCircuits.Cash.L.D q2793 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2804 _ _ _ (RankCircuits.Cash.L.refute _ _ q2849) (RankCircuits.Cash.L.refute _ _ q2849) q2843 rfl
   have q2853 := fun (q2842 : RankCircuits.Cash.L.D q2818 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q2797 q2812 q2814 q2817 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q2851) q2842 (RankCircuits.Cash.L.packD _ _ q2810)
     (@RankCircuits.Cash.L.negD ℝ _ q2796 _ 7 q2821 (@RankCircuits.Cash.L.topD ℝ _ q2796)) rfl
   have q2855 := fun (q2839 : RankCircuits.Cash.L.D q2840 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2841 _ _ _ (RankCircuits.Cash.L.refute _ _ q2853) (RankCircuits.Cash.L.refute _ _ q239) q2839 rfl
   have q2856 := @RankCircuits.Cash.L.weaken ℝ _ q2840 1 3 rfl (RankCircuits.Cash.L.refute _ _ q2855)
   have q2857 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q2838 q2856
   have q2859 := fun (q2828 : RankCircuits.Cash.L.D q2834 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2837 q2857 q2828
   have q2860 := @RankCircuits.Cash.L.unpackD ℝ q5 q2834 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2859)
   have q2861 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2829) (@Eq.refl Bool true)
   have q2862 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2832) (@Eq.refl Bool true)
   have q2863 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q2864 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2832
   have q2865 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2862 q2863 (@RankCircuits.Cash.Proof.aj ℝ q5 q2864 q641)
   let q2866 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2829
   let q2867 := RankCircuits.Cash.Proof.node q2864 q641
   have q2868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2861 q2865 (@RankCircuits.Cash.Proof.aj ℝ q5 q2866 q2867)
   have q2869 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2824 q2827) (RankCircuits.Cash.Proof.heqMul _ _ _ q2860 q2868) (@RankCircuits.Cash.Proof.both ℝ _ _ q2816 q2866 q2867 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q2866) (@RankCircuits.Cash.Proof.aj ℝ _ q2816 q2867) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2870 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q655
   have q2871 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2150 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2872 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2873 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q655) 1 RankCircuits.Cash.Proof.eps
   let q2874 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2873
   have q2875 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2872 (@RankCircuits.Cash.Proof.azl ℝ q5 q2874)
   have q2876 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2147 q2870 q656 q2871 q2875
   have q2877 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2873 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2878 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2872 q2877 q134
   have q2879 := RankCircuits.Cash.L.negD _ _ 4 q2878 (RankCircuits.Cash.L.packD _ _ q2876)
   have q2880 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q2881 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q2882 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2880 q2881 (@RankCircuits.Cash.Proof.aj ℝ _ q2151 _)
   have q2883 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2882 q2879
   have q2884 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2873)) RankCircuits.Cash.Proof.Kind.eq q2883
   have q2885 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000000000, 0⟩) (⟨0, 256000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q2886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256000000000, 0⟩) (⟨128000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q2887 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2885 q2886 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2888 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2869 (RankCircuits.Cash.Proof.heqMul _ _ _ q2884 q2887) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q2889 := RankCircuits.Cash.Proof.leaf ⟨0, 256000000000, 0⟩ q2150
   let q2890 := RankCircuits.Cash.Proof.node q2709 q2889
   have q2891 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2709 q2889) (@RankCircuits.Cash.Proof.aj ℝ q5 q2890 q540)
   let q2892 := RankCircuits.Cash.Proof.node q2890 q540
   have q2893 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2891 (@RankCircuits.Cash.Proof.aj ℝ q5 q2755 q2892)
   let q2894 := RankCircuits.Cash.Proof.node q2755 q2892
   have q2895 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2893 (@RankCircuits.Cash.Proof.aj ℝ q5 q2730 q2894)
   let q2896 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2791) q2866) (RankCircuits.Cash.Proof.leaf ⟨128000000000, 0, 0⟩ q2873)
   let q2897 := RankCircuits.Cash.Proof.node q2757 q2816
   have q2898 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2757 q2816) (@RankCircuits.Cash.Proof.aj ℝ q5 q2897 q2764)
   let q2899 := RankCircuits.Cash.Proof.node q2897 q2764
   have q2900 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2898 (@RankCircuits.Cash.Proof.aj ℝ q5 q2899 q2867)
   have q2901 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2784 q2896) (RankCircuits.Cash.Proof.node q2899 q2867)
   have q2902 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2784 q2896) q2900 q2901
   have q2903 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2895 q2902 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q2904 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2789 q2888 q2903
   have q2905 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2643 (⟨0, 81920000, 0⟩) (⟨81920000, 0, 0⟩) rfl
   have q2906 := @RankCircuits.Cash.Proof.right0 ℝ _ q2710 q2731 q2654 RankCircuits.Cash.Proof.z q2731 q2905 (@RankCircuits.Cash.Proof.azl ℝ q5 q2731)
   let q2907 := RankCircuits.Cash.Proof.node q2731 q2756
   have q2908 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q2710 q2731) q2756 q2654 q2731 q2907 q2906 (@RankCircuits.Cash.Proof.aj ℝ q5 q2731 q2756)
   have q2909 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2908 (@RankCircuits.Cash.Proof.aj ℝ q5 q2907 q2775)
   let q2910 := RankCircuits.Cash.Proof.node q2907 q2775
   have q2911 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2909 (@RankCircuits.Cash.Proof.aj ℝ q5 q2910 q2896)
   let q2912 := RankCircuits.Cash.Proof.node q2910 q2896
   have q2913 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2911 (@RankCircuits.Cash.Proof.aj ℝ q5 q2685 q2912)
   let q2914 := RankCircuits.Cash.Proof.node q2864 q2681
   have q2915 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2681 q2864) (@RankCircuits.Cash.Proof.aj ℝ q5 q2914 q641)
   let q2916 := RankCircuits.Cash.Proof.node q2914 q641
   have q2917 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2915 (@RankCircuits.Cash.Proof.aj ℝ q5 q2899 q2916)
   let q2918 := RankCircuits.Cash.Proof.node q2685 q2912
   let q2919 := RankCircuits.Cash.Proof.node q2899 q2916
   have q2920 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2913 q2917 (@RankCircuits.Cash.Proof.aj ℝ q5 q2918 q2919)
   let q2921 := RankCircuits.Cash.Proof.node q2689 q2730
   have q2922 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2689 q2730) (@RankCircuits.Cash.Proof.aj ℝ q5 q2921 q2894)
   have q2923 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2921 q2894) (RankCircuits.Cash.Proof.node q2918 q2919)
   have q2924 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2922 q2920 q2923
   have q2925 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2692 q2904 q2924
   let q2927 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q448) 1 RankCircuits.Cash.Proof.eps
   let q2928 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2927
   let q2929 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q450) 1 RankCircuits.Cash.Proof.eps
   let q2930 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2928 q1112) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2929)
   have q2931 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q450
   have q2932 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q448
   let q2933 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2929
   have q2934 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q2928)
   have q2935 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2929 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2934 q2935 (@RankCircuits.Cash.Proof.azr ℝ q5 q2928)
   have q2937 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2931 q1101 q2932 q404 (@RankCircuits.Cash.Proof.ajs ℝ q5 q2933 q1107) q2936
   have q2938 := @RankCircuits.Cash.L.weaken ℝ _ q448 1 3 rfl (RankCircuits.Cash.L.refute _ _ q506)
   have q2940 := fun (q2926 : RankCircuits.Cash.L.D q2930 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2937 q2938 q2926
   have q2941 := @RankCircuits.Cash.L.unpackD ℝ q5 q2930 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2940)
   have q2942 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2929) rfl
   have q2943 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2927) (@Eq.refl Bool true)
   have q2944 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q2945 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q2927
   let q2946 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1106
   have q2947 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2943 q2944 (@RankCircuits.Cash.Proof.aj ℝ q5 q2945 q2946)
   let q2948 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q2929
   have q2949 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2945 q2946) q2948
   have q2950 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2947 q2942 q2949
   have q2951 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q323
   have q2952 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q320
   let q2953 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q323) 1 RankCircuits.Cash.Proof.eps
   have q2954 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2953 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2955 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2953 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2956 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q320) 1 RankCircuits.Cash.Proof.eps
   let q2957 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2956
   have q2958 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2955 (@RankCircuits.Cash.Proof.azr ℝ q5 q2957)
   have q2959 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2951 q2952 q321 q2954 q2958
   have q2960 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2959)
   have q2961 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2956) (@Eq.refl Bool true)
   have q2962 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2953) rfl
   let q2963 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q2956
   let q2964 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q2953
   have q2965 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2961 q2962 (@RankCircuits.Cash.Proof.aj ℝ q5 q2963 q2964)
   have q2966 := RankCircuits.Cash.Proof.preB q21 _ _ _ 2500 2500 q31
   have q2967 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2966 rfl
   let q2968 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q21 2500 RankCircuits.Cash.Proof.eps)
   have q2969 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q2968
   let q2970 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2968) 1 RankCircuits.Cash.Proof.eps
   have q2971 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2970 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2972 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2970 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2973 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1921)
   have q2974 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2972 q2973
   have q2975 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2969 q1917 q2967 q2971 q2974
   have q2976 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2975)
   have q2977 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000000000, 0, 0⟩) (⟨4000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1921) rfl
   have q2978 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4000000000, 0, 0⟩) (⟨0, 8000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2970) (@Eq.refl Bool true)
   let q2979 := RankCircuits.Cash.Proof.leaf ⟨4000000000, 0, 0⟩ q1921
   let q2980 := RankCircuits.Cash.Proof.leaf ⟨0, 8000000000, 0⟩ q2970
   have q2981 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2977 q2978 (@RankCircuits.Cash.Proof.aj ℝ q5 q2979 q2980)
   have q2982 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2960 q2965) (RankCircuits.Cash.Proof.heqMul _ _ _ q2976 q2981) (@RankCircuits.Cash.Proof.both ℝ _ q2963 q2964 q2979 q2980 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q2963 q2979) (@RankCircuits.Cash.Proof.aj ℝ _ q2964 q2980) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2983 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2941 q2950) q2982 (@RankCircuits.Cash.Proof.both ℝ _ _ q2948 _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q2945 q2946 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2945 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2946)) (@RankCircuits.Cash.Proof.ajs ℝ _ q2948 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q2984 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q791 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2985 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q791 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2986 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1464)
   have q2987 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2985 q2986
   have q2988 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q787 q1462 q274 q2984 q2987
   have q2989 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1464 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2990 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q791) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1464) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q791) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1464) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2985 q2989 q134
   have q2991 := RankCircuits.Cash.L.negD _ _ 4 q2990 (RankCircuits.Cash.L.packD _ _ q2988)
   have q2992 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q791) rfl
   have q2993 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1464) rfl
   let q2994 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1464
   have q2995 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2992 q2993 (@RankCircuits.Cash.Proof.aj ℝ q5 q792 q2994)
   have q2996 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q2995 q2991
   have q2997 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q792 q2994) RankCircuits.Cash.Proof.Kind.eq q2996
   have q2998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q791) rfl
   have q2999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1464) rfl
   let q3000 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q791
   let q3001 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1464
   have q3002 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2998 q2999 (@RankCircuits.Cash.Proof.aj ℝ q5 q3000 q3001)
   let q3008 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q807 q179) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q819)
   have q3009 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q806 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3010 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q806) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) q807 q179 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3009 q175 q134
   have q3011 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q819)
   have q3012 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3010 q3011
   have q3013 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q802 q84 q817 q61 (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q179) q3012
   have q3014 := @RankCircuits.Cash.L.weaken ℝ _ q59 1 3 rfl (RankCircuits.Cash.L.refute _ _ q196)
   have q3015 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q819 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3016 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q806 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3017 := @RankCircuits.Cash.Proof.both ℝ _ q807 q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q806) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3016 q177 q134
   have q3018 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3017 q3015 q134
   have q3020 := fun (q3007 : RankCircuits.Cash.L.D q3008 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3013 q3014 (RankCircuits.Cash.L.negD _ _ _ q3018 q3007)
   have q3021 := @RankCircuits.Cash.L.unpackD ℝ q5 q3008 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3020)
   have q3022 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 639999999999968, 0⟩) (⟨639999999999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q819) rfl
   have q3023 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639999999999968, 0⟩) (⟨0, 639999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q806) rfl
   have q3024 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639999999999968, 0⟩) (⟨0, 639999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   let q3025 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999968, 0⟩ q806
   let q3026 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999968, 0⟩ q174
   have q3027 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3023 q3024 (@RankCircuits.Cash.Proof.aj ℝ q5 q3025 q3026)
   let q3028 := RankCircuits.Cash.Proof.leaf ⟨639999999999968, 0, 0⟩ q819
   have q3029 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3025 q3026) q3028
   have q3030 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3027 q3022 q3029
   have q3035 := fun (q3033 : RankCircuits.Cash.L.D q1114 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1101 (RankCircuits.Cash.L.linkGiven _ _ _ q1086 q1087) q1103 q1108 1 _ 6 1 (RankCircuits.Cash.L.packD _ _ q328)
     (@RankCircuits.Cash.L.topD ℝ q5 q1056) q1099 (@RankCircuits.Cash.L.negD ℝ _ q1114 _ 2 q1113 q3033) rfl
   have q3036 := @RankCircuits.Cash.L.unpackD ℝ q5 q1114 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q3035)
   have q3037 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨20000, 0, 0⟩) rfl
   have q3038 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1104) rfl
   have q3039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20000, 0, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q3040 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q1104
   have q3041 := @RankCircuits.Cash.Proof.aj ℝ q5 q3040 (RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q1106)
   have q3042 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3038 q3039 q3041
   have q3043 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3036 q3037 q3042
   have q3044 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q462
   have q3045 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3046 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q3047 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
   let q3048 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3047
   have q3049 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3046 (@RankCircuits.Cash.Proof.azl ℝ q5 q3048)
   have q3050 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2105 q3044 q386 q3045 q3049
   have q3051 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3047 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3052 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3046 q3051 q134
   have q3053 := RankCircuits.Cash.L.negD _ _ 4 q3052 (RankCircuits.Cash.L.packD _ _ q3050)
   have q3054 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2100) rfl
   have q3055 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3047) rfl
   let q3056 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3047
   have q3057 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3054 q3055 (@RankCircuits.Cash.Proof.aj ℝ q5 q2101 q3056)
   have q3058 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3057 q3053
   have q3059 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2101 q3056) RankCircuits.Cash.Proof.Kind.eq q3058
   have q3060 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2100) rfl
   have q3061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1024, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3047) rfl
   let q3062 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q2100
   let q3063 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q3047
   have q3064 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3060 q3061 (@RankCircuits.Cash.Proof.aj ℝ q5 q3062 q3063)
   have q3065 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q3043 (RankCircuits.Cash.Proof.heqMul _ _ _ q3059 q3064) (@RankCircuits.Cash.Proof.both ℝ _ q3040 _ q3062 q3063 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q3040 q3062) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3063) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q3066 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2357 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3067 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2357 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3068 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1741)
   have q3069 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3067 q3068
   have q3070 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2359 q1740 q37 q3066 q3069
   have q3071 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1741 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3072 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2357) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1741) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2357) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1741) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3067 q3071 q134
   have q3073 := RankCircuits.Cash.L.negD _ _ 4 q3072 (RankCircuits.Cash.L.packD _ _ q3070)
   have q3074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2357) rfl
   have q3075 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1741) rfl
   let q3076 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1741
   have q3077 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3074 q3075 (@RankCircuits.Cash.Proof.aj ℝ q5 q2362 q3076)
   have q3078 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3077 q3073
   have q3079 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2362 q3076) RankCircuits.Cash.Proof.Kind.eq q3078
   have q3080 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 79999999999996, 0⟩) (⟨0, 79999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2357) rfl
   have q3081 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 79999999999996, 0⟩) (⟨39999999999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1741) rfl
   let q3082 := RankCircuits.Cash.Proof.leaf ⟨0, 79999999999996, 0⟩ q2357
   let q3083 := RankCircuits.Cash.Proof.leaf ⟨39999999999998, 0, 0⟩ q1741
   have q3084 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3080 q3081 (@RankCircuits.Cash.Proof.aj ℝ q5 q3082 q3083)
   have q3085 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q3065 (RankCircuits.Cash.Proof.heqMul _ _ _ q3079 q3084) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q3082 q3083 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q3062 q3040 q3082 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3040 q3082) (@RankCircuits.Cash.Proof.aj ℝ _ q3062 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3083) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q3087 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨32, 0, 0⟩) (⟨0, 20000, 0⟩) (⟨0, 19968, 0⟩) rfl
   let q3088 := RankCircuits.Cash.Proof.leaf ⟨0, 19968, 0⟩ q1106
   have q3089 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3087 (@RankCircuits.Cash.Proof.aj ℝ q5 q3088 q3063)
   let q3090 := RankCircuits.Cash.Proof.node q3088 q3063
   have q3091 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3089 (@RankCircuits.Cash.Proof.aj ℝ q5 q3090 q3083)
   let q3092 := RankCircuits.Cash.Proof.node q3001 (RankCircuits.Cash.Proof.node q578 q3028)
   let q3093 := RankCircuits.Cash.Proof.node q3090 q3083
   have q3094 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3091 (@RankCircuits.Cash.Proof.aj ℝ q5 q3092 q3093)
   let q3095 := RankCircuits.Cash.Proof.node q2945 (RankCircuits.Cash.Proof.node q2963 q2979)
   let q3096 := RankCircuits.Cash.Proof.node q3092 q3093
   have q3097 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3094 (@RankCircuits.Cash.Proof.aj ℝ q5 q3095 q3096)
   let q3098 := RankCircuits.Cash.Proof.node q2964 q2980
   let q3099 := RankCircuits.Cash.Proof.node q580 q2948
   have q3100 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2948 q580) (@RankCircuits.Cash.Proof.aj ℝ q5 q3098 q3099)
   let q3101 := RankCircuits.Cash.Proof.node q3095 q3096
   let q3102 := RankCircuits.Cash.Proof.node q3098 q3099
   have q3103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3097 q3100 (@RankCircuits.Cash.Proof.aj ℝ q5 q3101 q3102)
   let q3104 := RankCircuits.Cash.Proof.node q3000 q3025
   have q3105 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q3104 q3026) (RankCircuits.Cash.Proof.node q3062 (RankCircuits.Cash.Proof.node q3040 q3082)))
     (RankCircuits.Cash.Proof.node q3101 q3102)
   have q3106 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3103 q3105
   let q3108 := RankCircuits.Cash.Proof.node q3082 q540
   have q3109 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q540 q3082) (@RankCircuits.Cash.Proof.aj ℝ q5 q3040 q3108)
   let q3110 := RankCircuits.Cash.Proof.node q3062 q2890
   let q3111 := RankCircuits.Cash.Proof.node q3040 q3108
   have q3112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2890 q3062) q3109 (@RankCircuits.Cash.Proof.aj ℝ q5 q3110 q3111)
   let q3113 := RankCircuits.Cash.Proof.node q3110 q3111
   have q3114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3112 (@RankCircuits.Cash.Proof.aj ℝ q5 q2755 q3113)
   let q3115 := RankCircuits.Cash.Proof.node q3026 q2689
   have q3116 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2689 q3026) (@RankCircuits.Cash.Proof.aj ℝ q5 q3104 q3115)
   let q3117 := RankCircuits.Cash.Proof.node q3104 q3115
   have q3118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3116 (@RankCircuits.Cash.Proof.aj ℝ q5 q3117 q2730)
   have q3119 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3117 q2730) (RankCircuits.Cash.Proof.node q2755 q3113)
   have q3120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3118 q3114 q3119
   have q3121 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q575 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3122 := @RankCircuits.Cash.Proof.left1 ℝ _ q2897 q2764 q580 RankCircuits.Cash.Proof.z q2897 q3121 (@RankCircuits.Cash.Proof.azr ℝ q5 q2897)
   let q3123 := RankCircuits.Cash.Proof.node q2897 q2948
   have q3124 := @RankCircuits.Cash.Proof.right0 ℝ _ q580 q2948 q2899 q2897 q3123 q3122 (@RankCircuits.Cash.Proof.aj ℝ q5 q2897 q2948)
   have q3125 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3124 (@RankCircuits.Cash.Proof.aj ℝ q5 q3098 q3123)
   let q3126 := RankCircuits.Cash.Proof.node q3098 q3123
   have q3127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3125 (@RankCircuits.Cash.Proof.aj ℝ q5 q3126 q2916)
   have q3128 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2918 q3101) (RankCircuits.Cash.Proof.node q3126 q2916)
   have q3129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2918 q3101) q3127 q3128
   have q3130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3120 q3129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3132 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q3134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2953
   have q3135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3133 (@RankCircuits.Cash.Proof.azl ℝ q5 q3134)
   have q3136 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1215 q2951 q324 q3132 q3135
   have q3137 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2953 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3133 q3137 q134
   have q3139 := RankCircuits.Cash.L.negD _ _ 4 q3138 (RankCircuits.Cash.L.packD _ _ q3136)
   have q3140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1211) rfl
   have q3141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2953) rfl
   let q3142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2953
   have q3143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3140 q3141 (@RankCircuits.Cash.Proof.aj ℝ q5 q1212 q3142)
   have q3144 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3143 q3139
   have q3145 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1212 q3142) RankCircuits.Cash.Proof.Kind.eq q3144
   have q3146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1211) rfl
   have q3147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2953) rfl
   let q3148 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 0⟩ q1211
   let q3149 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q2953
   have q3150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3146 q3147 (@RankCircuits.Cash.Proof.aj ℝ q5 q3148 q3149)
   have q3151 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1467 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3152 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1467 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3153 := @RankCircuits.Cash.Proof.left1 ℝ _ q1199 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1467) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1467) RankCircuits.Cash.Proof.z q1199 q3152 (@RankCircuits.Cash.Proof.azr ℝ q5 q1199)
   have q3154 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1463 q1185 q266 q3151 q3153
   have q3155 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q3154)
   have q3156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1187) rfl
   have q3157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1467) rfl
   let q3158 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1187
   let q3159 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1467
   have q3160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3156 q3157 (@RankCircuits.Cash.Proof.aj ℝ q5 q3158 q3159)
   have q3161 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q3162 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q3163 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q3164 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3162 q3163
   have q3165 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q89 q3164)
   have q3166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3162 q157 q134
   have q3167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q31 rfl
   have q3168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q150 rfl
   have q3169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3167 q3168 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3170 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q3161 q3169 (RankCircuits.Cash.L.negD _ _ 1 q3166 q3165)
   have q3171 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q3172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q3171 q134
   have q3173 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q3172 q3170)
   have q3174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨480453020073390565886329759938879, 0, 24999999⟩) (⟨0, 480453020073390565886329759938879, 24999999⟩) q31 rfl
   have q3175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨480453020073390565886329759938879, 0, 24999999⟩) (⟨27725887599998059049238562, 0, 0⟩) q150 rfl
   have q3176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3174 q3175 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3177 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3173 q625 q3176
   have q3178 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3155 q3160) q3177 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q3179 := RankCircuits.Cash.Proof.node q3148 q3158
   have q3180 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3148 q3158) (@RankCircuits.Cash.Proof.aj ℝ q5 q3179 q3159)
   let q3181 := RankCircuits.Cash.Proof.node q3179 q3159
   have q3182 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3181
   have q3183 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3180 q3182
   have q3184 := @RankCircuits.Cash.Proof.aj ℝ q5 q3149 (RankCircuits.Cash.Proof.leaf ⟨27725887599998059049238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q3185 := RankCircuits.Cash.Proof.node q3149 (RankCircuits.Cash.Proof.leaf ⟨27725887599998059049238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q3186 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3181) q3185
   have q3187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3183 q3184 q3186
   have q3188 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3145 q3150) q3178 q3187
   have q3189 := RankCircuits.Cash.Proof.preB q21 _ _ _ 1250 1250 q31
   have q3190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q3189 rfl
   have q3191 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1395 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3192 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1395 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3193 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2970)
   have q3194 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3192 q3193
   have q3195 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1393 q2969 q3190 q3191 q3194
   have q3196 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2970 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3197 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1395) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2970) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1395) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2970) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3192 q3196 q134
   have q3198 := RankCircuits.Cash.L.negD _ _ 4 q3197 (RankCircuits.Cash.L.packD _ _ q3195)
   have q3199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   have q3200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2970) rfl
   let q3201 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2970
   have q3202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3199 q3200 (@RankCircuits.Cash.Proof.aj ℝ q5 q1396 q3201)
   have q3203 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3202 q3198
   have q3204 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1396 q3201) RankCircuits.Cash.Proof.Kind.eq q3203
   have q3205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000000000, 0⟩) (⟨0, 16000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   have q3206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16000000000, 0⟩) (⟨8000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2970) rfl
   let q3207 := RankCircuits.Cash.Proof.leaf ⟨0, 16000000000, 0⟩ q1395
   let q3208 := RankCircuits.Cash.Proof.leaf ⟨8000000000, 0, 0⟩ q2970
   have q3209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3205 q3206 (@RankCircuits.Cash.Proof.aj ℝ q5 q3207 q3208)
   have q3210 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q442
   let q3211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q442) 1 RankCircuits.Cash.Proof.eps
   have q3212 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3213 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3214 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1755)
   have q3215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3213 q3214
   have q3216 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3210 q1754 q416 q3212 q3215
   have q3217 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q3216)
   have q3218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1755) rfl
   have q3219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3211) (@Eq.refl Bool true)
   let q3220 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q3211
   have q3221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3218 q3219 (@RankCircuits.Cash.Proof.aj ℝ q5 q1758 q3220)
   have q3222 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q446
   have q3223 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q444
   let q3224 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q446) 1 RankCircuits.Cash.Proof.eps
   have q3225 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3224 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3226 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3224 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q3227 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q444) 1 RankCircuits.Cash.Proof.eps
   let q3228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3227
   have q3229 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3226 (@RankCircuits.Cash.Proof.azr ℝ q5 q3228)
   have q3230 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3222 q3223 q410 q3225 q3229
   have q3231 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q3230)
   have q3232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3227) (@Eq.refl Bool true)
   have q3233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3224) (@Eq.refl Bool true)
   let q3234 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q3227
   let q3235 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q3224
   have q3236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3232 q3233 (@RankCircuits.Cash.Proof.aj ℝ q5 q3234 q3235)
   have q3237 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3217 q3221) (RankCircuits.Cash.Proof.heqMul _ _ _ q3231 q3236) (@RankCircuits.Cash.Proof.right0 ℝ _ q3234 q3235 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1758 q3220 q3234 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1758 q3234) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3220)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3235))
   let q3238 := RankCircuits.Cash.Proof.node q1758 q3234
   let q3239 := RankCircuits.Cash.Proof.node q3208 q3238
   have q3240 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3208 q3238) (@RankCircuits.Cash.Proof.aj ℝ q5 q3239 q3220)
   let q3241 := RankCircuits.Cash.Proof.node q3239 q3220
   have q3242 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3240 (@RankCircuits.Cash.Proof.aj ℝ q5 q3241 q3235)
   have q3243 := @RankCircuits.Cash.Proof.aj ℝ q5 q3207 (RankCircuits.Cash.Proof.node q3241 q3235)
   have q3244 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3242 q3243
   have q3245 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3204 q3209) q3237 q3244
   let q3246 := RankCircuits.Cash.Proof.node q3207 q3159
   have q3247 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3159 q3207) (@RankCircuits.Cash.Proof.aj ℝ q5 q3179 q3246)
   let q3248 := RankCircuits.Cash.Proof.node q3179 q3246
   have q3249 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3248
   have q3250 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3247 q3249
   let q3251 := RankCircuits.Cash.Proof.node q3185 q3239
   have q3252 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3185 q3239) (@RankCircuits.Cash.Proof.aj ℝ q5 q3251 q3220)
   let q3253 := RankCircuits.Cash.Proof.node q3251 q3220
   have q3254 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3252 (@RankCircuits.Cash.Proof.aj ℝ q5 q3253 q3235)
   have q3255 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3248) (RankCircuits.Cash.Proof.node q3253 q3235)
   have q3256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3250 q3254 q3255
   have q3257 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q3188 q3245 q3256
   have q3258 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1004
   have q3259 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1674 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3260 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1674 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q3261 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1004) 1 RankCircuits.Cash.Proof.eps
   let q3262 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3261
   have q3263 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3260 (@RankCircuits.Cash.Proof.azl ℝ q5 q3262)
   have q3264 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1679 q3258 q1002 q3259 q3263
   have q3265 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3260 q3265 q134
   have q3267 := RankCircuits.Cash.L.negD _ _ 4 q3266 (RankCircuits.Cash.L.packD _ _ q3264)
   have q3268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1674) rfl
   have q3269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   let q3270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3261
   have q3271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3268 q3269 (@RankCircuits.Cash.Proof.aj ℝ q5 q1675 q3270)
   have q3272 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3271 q3267
   have q3273 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1675 q3270) RankCircuits.Cash.Proof.Kind.eq q3272
   have q3274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1674) rfl
   have q3275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240000, 0⟩) (⟨5120000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   let q3276 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q1674
   let q3277 := RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q3261
   have q3278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3274 q3275 (@RankCircuits.Cash.Proof.aj ℝ q5 q3276 q3277)
   have q3279 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q651
   let q3280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q651) 1 RankCircuits.Cash.Proof.eps
   have q3281 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3282 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3280 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3283 := @RankCircuits.Cash.Proof.left1 ℝ _ q640 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q3280) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q3280) RankCircuits.Cash.Proof.z q640 q3282 (@RankCircuits.Cash.Proof.azr ℝ q5 q640)
   have q3284 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3279 q637 q649 q3281 q3283
   have q3285 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q3284)
   have q3286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000, 0, 0⟩) (⟨32000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) rfl
   have q3287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32000000000, 0, 0⟩) (⟨0, 64000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3280) (@Eq.refl Bool true)
   let q3288 := RankCircuits.Cash.Proof.leaf ⟨32000000000, 0, 0⟩ q635
   let q3289 := RankCircuits.Cash.Proof.leaf ⟨0, 64000000000, 0⟩ q3280
   have q3290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3286 q3287 (@RankCircuits.Cash.Proof.aj ℝ q5 q3288 q3289)
   have q3291 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2646 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3292 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2646 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3293 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2646) q987 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2646) RankCircuits.Cash.Proof.z q987 q3292 (@RankCircuits.Cash.Proof.azl ℝ q5 q987)
   have q3294 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2642 q983 q1070 q3291 q3293
   have q3295 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q978 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3292 q3295 q134
   have q3297 := RankCircuits.Cash.L.negD _ _ 4 q3296 (RankCircuits.Cash.L.packD _ _ q3294)
   have q3298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2646) rfl
   have q3299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q978) rfl
   let q3300 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q978
   have q3301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3298 q3299 (@RankCircuits.Cash.Proof.aj ℝ q5 q2647 q3300)
   have q3302 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3301 q3297
   have q3303 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2647 q3300) RankCircuits.Cash.Proof.Kind.eq q3302
   have q3304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2646) rfl
   have q3305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960000, 0⟩) (⟨20480000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q978) rfl
   let q3306 := RankCircuits.Cash.Proof.leaf ⟨0, 40960000, 0⟩ q2646
   let q3307 := RankCircuits.Cash.Proof.leaf ⟨20480000, 0, 0⟩ q978
   have q3308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3304 q3305 (@RankCircuits.Cash.Proof.aj ℝ q5 q3306 q3307)
   have q3309 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3285 q3290) (RankCircuits.Cash.Proof.heqMul _ _ _ q3303 q3308) (@RankCircuits.Cash.Proof.right1 ℝ _ q3306 q3307 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q3288 q3289 q3307 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3288 q3307) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3289)) (@RankCircuits.Cash.Proof.aj ℝ _ q3306 _))
   let q3310 := RankCircuits.Cash.Proof.node q3288 q3307
   let q3311 := RankCircuits.Cash.Proof.node q3277 q3310
   have q3312 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3277 q3310) (@RankCircuits.Cash.Proof.aj ℝ q5 q3311 q3289)
   let q3313 := RankCircuits.Cash.Proof.node q3311 q3289
   have q3314 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3312 (@RankCircuits.Cash.Proof.aj ℝ q5 q3306 q3313)
   have q3315 := @RankCircuits.Cash.Proof.aj ℝ q5 q3276 (RankCircuits.Cash.Proof.node q3306 q3313)
   have q3316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3314 q3315
   have q3317 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3273 q3278) q3309 q3316
   have q3319 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3320 := @RankCircuits.Cash.Proof.left1 ℝ _ q1919 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)) q979 RankCircuits.Cash.Proof.z q1919 q3319
     (@RankCircuits.Cash.Proof.azr ℝ q5 q1919)
   have q3321 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q990 (@RankCircuits.Cash.Proof.azr ℝ q5 q1925)
   have q3327 := fun (q3325 : RankCircuits.Cash.L.D q1392 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1390 _ _ _ (RankCircuits.Cash.L.refute _ _ q709) (RankCircuits.Cash.L.refute _ _ q709) q3325 rfl
   have q3329 := fun (q3324 : RankCircuits.Cash.L.D q2968 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q3190 _ _ _ (RankCircuits.Cash.L.refute _ _ q3327) (RankCircuits.Cash.L.refute _ _ q3327) q3324 rfl
   have q3331 := fun (q3323 : RankCircuits.Cash.L.D q1916 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2967 _ _ _ (RankCircuits.Cash.L.refute _ _ q3329) (RankCircuits.Cash.L.refute _ _ q3329) q3323 rfl
   have q3333 := fun (q3322 : RankCircuits.Cash.L.D q1919 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1915 _ _ _ (RankCircuits.Cash.L.refute _ _ q3331) (RankCircuits.Cash.L.refute _ _ q3331) q3322 rfl
   have q3334 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21)
   have q3335 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3334 q683
   have q3336 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3335 q680
   have q3337 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3336 q677
   have q3338 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q3337 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q674
   have q3339 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3338 q671
   have q3340 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q3339 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q668
   have q3341 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3340 q665
   have q3342 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q3341 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q662
   have q3343 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3342 q659
   have q3344 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3343 q656
   have q3345 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3344 q653
   have q3346 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3345 q649
   have q3347 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q3346 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q21) q639
   have q3348 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3347 q1390
   have q3349 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3348 q3190
   have q3350 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3349 q2967
   have q3351 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q3350 q1915
   have q3352 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1918 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3353 := RankCircuits.Cash.Proof.normNeg _ _ _ q3351 q3352
   have q3354 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 p.L) q3353 (@RankCircuits.Cash.Proof.ajs ℝ _ q979 _)
   have q3355 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q3354 (Stage.gap_A p)
   have q3356 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1918 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3357 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3356 q3357 q134
   have q3359 := RankCircuits.Cash.L.negD _ _ 5 q3358 (RankCircuits.Cash.L.packD _ _ q3355)
   have q3361 := fun (q3318 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1925 q981) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1920 q984 q3320 q3321 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q3333)
     (@RankCircuits.Cash.L.topD ℝ q5 q979) q3359 q3318 (@Eq.refl Bool true)
   have q3362 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1924 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3362 q990 q134
   have q3364 := RankCircuits.Cash.L.negD _ _ _ q3363 (RankCircuits.Cash.L.refute _ _ q3361)
   have q3365 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1924) q988) RankCircuits.Cash.Proof.Kind.ge q3364
   have q3366 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2000000000, 0, 0⟩) rfl
   have q3367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000000000, 0, 0⟩) (⟨0, 2000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1924) rfl
   have q3368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000000, 0, 0⟩) (⟨2000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q3369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3367 q3368 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3370 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3365 q3366 q3369
   have q3371 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1894 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3372 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1894 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q3373 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1894
   have q3374 := @RankCircuits.Cash.Proof.left0 ℝ _ q1901 q2816 q3373 RankCircuits.Cash.Proof.z q2816 q3372 (@RankCircuits.Cash.Proof.azl ℝ q5 q2816)
   have q3375 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1888 q2797 q2804 q3371 q3374
   have q3376 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2794 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3372 q3376 q134
   have q3378 := RankCircuits.Cash.L.negD _ _ 4 q3377 (RankCircuits.Cash.L.packD _ _ q3375)
   have q3379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1894) rfl
   have q3380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2794) rfl
   let q3381 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2794
   have q3382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3379 q3380 (@RankCircuits.Cash.Proof.aj ℝ q5 q1895 q3381)
   have q3383 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3382 q3378
   have q3384 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1895 q3381) RankCircuits.Cash.Proof.Kind.eq q3383
   have q3385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1894) rfl
   have q3386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2794) rfl
   have q3387 := @RankCircuits.Cash.Proof.mulL ℝ _ q1895 q3381 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3373 q2795 (RankCircuits.Cash.Proof.node q3373 q2795) q3385 q3386
     (@RankCircuits.Cash.Proof.aj ℝ q5 q3373 q2795)
   have q3388 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2405 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3389 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2405 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3390 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2168)
   have q3391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3389 q3390
   have q3392 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2402 q2166 q680 q3388 q3391
   have q3393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3394 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2405) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2168) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2405) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2168) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3389 q3393 q134
   have q3395 := RankCircuits.Cash.L.negD _ _ 4 q3394 (RankCircuits.Cash.L.packD _ _ q3392)
   have q3396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2405) rfl
   have q3397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2168) rfl
   let q3398 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2168
   have q3399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3396 q3397 (@RankCircuits.Cash.Proof.aj ℝ q5 q2406 q3398)
   have q3400 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3399 q3395
   have q3401 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2406 q3398) RankCircuits.Cash.Proof.Kind.eq q3400
   have q3402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192000000000, 0⟩) (⟨0, 8192000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2405) rfl
   have q3403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192000000000, 0⟩) (⟨4096000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2168) rfl
   let q3404 := RankCircuits.Cash.Proof.leaf ⟨0, 8192000000000, 0⟩ q2405
   let q3405 := RankCircuits.Cash.Proof.leaf ⟨4096000000000, 0, 0⟩ q2168
   have q3406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3402 q3403 (@RankCircuits.Cash.Proof.aj ℝ q5 q3404 q3405)
   have q3407 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3384 q3387) (RankCircuits.Cash.Proof.heqMul _ _ _ q3401 q3406) (@RankCircuits.Cash.Proof.both ℝ _ q3373 q2795 q3404 q3405 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q3373 q3404) (@RankCircuits.Cash.Proof.aj ℝ _ q2795 q3405) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q3408 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q3370 q3407 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q3373 q3404 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q3373) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3404)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q3413 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q577
   let q3416 := RankCircuits.Cash.Proof.node q2795 q3405
   let q3417 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2000000000, 0, 0⟩ q980) q3416
   let q3418 := RankCircuits.Cash.Proof.node q3311 q3417
   have q3419 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3311 q3417) (@RankCircuits.Cash.Proof.aj ℝ q5 q605 q3418)
   let q3420 := RankCircuits.Cash.Proof.node q605 q3418
   have q3421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3419 (@RankCircuits.Cash.Proof.aj ℝ q5 q3420 q3289)
   let q3422 := RankCircuits.Cash.Proof.node q3306 q3413
   let q3423 := RankCircuits.Cash.Proof.node q3420 q3289
   have q3424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3306 q3413) q3421 (@RankCircuits.Cash.Proof.aj ℝ q5 q3422 q3423)
   let q3425 := RankCircuits.Cash.Proof.leaf ⟨0, 2000000000, 0⟩ q1924
   let q3426 := RankCircuits.Cash.Proof.node q3373 q3425
   let q3427 := RankCircuits.Cash.Proof.node q3276 q3426
   have q3428 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3276 q3426) (@RankCircuits.Cash.Proof.aj ℝ q5 q3427 q3404)
   have q3429 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3427 q3404) (RankCircuits.Cash.Proof.node q3422 q3423)
   have q3430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3428 q3424 q3429
   have q3432 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2735 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3433 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2735 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3434 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2259)
   have q3435 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3433 q3434
   have q3436 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2737 q2258 q1027 q3432 q3435
   have q3437 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2259 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3438 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2735) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2259) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2735) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q2259) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3433 q3437 q134
   have q3439 := RankCircuits.Cash.L.negD _ _ 4 q3438 (RankCircuits.Cash.L.packD _ _ q3436)
   have q3440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2735) rfl
   have q3441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2259) rfl
   let q3442 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2259
   have q3443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3440 q3441 (@RankCircuits.Cash.Proof.aj ℝ q5 q2739 q3442)
   have q3444 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3443 q3439
   have q3445 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2739 q3442) RankCircuits.Cash.Proof.Kind.eq q3444
   have q3446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2735) rfl
   have q3447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640000, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2259) rfl
   let q3448 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q2735
   let q3449 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q2259
   have q3450 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3446 q3447 (@RankCircuits.Cash.Proof.aj ℝ q5 q3448 q3449)
   have q3451 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q749 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3452 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q749 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3453 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1503)
   have q3454 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3452 q3453
   have q3455 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q743 q1501 q1037 q3451 q3454
   have q3456 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1503 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3457 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q749) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1503) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q749) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1503) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3452 q3456 q134
   have q3458 := RankCircuits.Cash.L.negD _ _ 4 q3457 (RankCircuits.Cash.L.packD _ _ q3455)
   have q3459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) rfl
   have q3460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1503) rfl
   let q3461 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1503
   have q3462 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3459 q3460 (@RankCircuits.Cash.Proof.aj ℝ q5 q750 q3461)
   have q3463 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3462 q3458
   have q3464 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q750 q3461) RankCircuits.Cash.Proof.Kind.eq q3463
   have q3465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80000, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) rfl
   have q3466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80000, 0⟩) (⟨40000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1503) rfl
   let q3467 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q749
   let q3468 := RankCircuits.Cash.Proof.leaf ⟨40000, 0, 0⟩ q1503
   have q3469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3465 q3466 (@RankCircuits.Cash.Proof.aj ℝ q5 q3467 q3468)
   have q3470 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3445 q3450) (RankCircuits.Cash.Proof.heqMul _ _ _ q3464 q3469) (@RankCircuits.Cash.Proof.right1 ℝ _ q3467 q3468 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q3448 q3449 q3468 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3449 q3468) (@RankCircuits.Cash.Proof.aj ℝ _ q3448 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q3467 _))
   let q3472 := RankCircuits.Cash.Proof.node q1544 (RankCircuits.Cash.Proof.node q988 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2005))
   have q3473 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1543 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3474 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2005)
   have q3475 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q990 q3474
   have q3476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3473 q3475 q3474
   have q3477 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1540 q984 q2002 q1060 (@RankCircuits.Cash.Proof.aj ℝ q5 q1544 q988) q3476
   have q3480 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1062)
   have q3482 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1064)
   have q3484 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1066)
   have q3486 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1068)
   have q3489 := fun (q3487 : RankCircuits.Cash.L.D q977 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q986 _ _ _ q3487 (@RankCircuits.Cash.L.topD ℝ q5 q979) (RankCircuits.Cash.L.refute _ _ q1160) rfl
   have q3490 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1070)
   have q3491 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q3489) q3490
   have q3493 := fun (q3485 : RankCircuits.Cash.L.D q2641 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1070 _ 5 _ q3485 q3486 q3491 rfl
   have q3495 := fun (q3483 : RankCircuits.Cash.L.D q2639 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1068 _ 5 _ q3483 q3484 (RankCircuits.Cash.L.refute _ _ q3493) rfl
   have q3497 := fun (q3481 : RankCircuits.Cash.L.D q2125 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1066 _ 5 _ q3481 q3482 (RankCircuits.Cash.L.refute _ _ q3495) rfl
   have q3499 := fun (q3479 : RankCircuits.Cash.L.D q2003 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1064 _ 5 _ q3479 q3480 (RankCircuits.Cash.L.refute _ _ q3497) rfl
   have q3501 := fun (q3478 : RankCircuits.Cash.L.D q2001 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1062 _ _ _ q3478 (@RankCircuits.Cash.L.topD ℝ q5 q2001) (RankCircuits.Cash.L.refute _ _ q3499) rfl
   have q3502 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1543 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3503 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2005 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3504 := @RankCircuits.Cash.Proof.both ℝ _ q988 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2005) q981 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q2005) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2745 q3503 q134
   have q3505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3502 q3504 q134
   have q3507 := fun (q3471 : RankCircuits.Cash.L.D q3472 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3477 (RankCircuits.Cash.L.refute _ _ q3501) (RankCircuits.Cash.L.negD _ _ _ q3505 q3471)
   have q3508 := @RankCircuits.Cash.L.unpackD ℝ q5 q3472 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3507)
   have q3509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655360000, 0⟩) (⟨0, 655360000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1543) rfl
   have q3510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655360000, 0⟩) (⟨0, 655360000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q3511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 655360000, 0⟩) (⟨655360000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2005) rfl
   let q3512 := RankCircuits.Cash.Proof.leaf ⟨0, 655360000, 0⟩ q980
   let q3513 := RankCircuits.Cash.Proof.leaf ⟨655360000, 0, 0⟩ q2005
   have q3514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3510 q3511 (@RankCircuits.Cash.Proof.aj ℝ q5 q3512 q3513)
   let q3515 := RankCircuits.Cash.Proof.leaf ⟨0, 655360000, 0⟩ q1543
   have q3516 := @RankCircuits.Cash.Proof.aj ℝ q5 q3515 (RankCircuits.Cash.Proof.node q3512 q3513)
   have q3517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3509 q3514 q3516
   let q3518 := RankCircuits.Cash.Proof.node q3449 q3468
   let q3519 := RankCircuits.Cash.Proof.node q3518 q3513
   have q3520 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3518 q3513) (@RankCircuits.Cash.Proof.aj ℝ q5 q3512 q3519)
   let q3521 := RankCircuits.Cash.Proof.node q3512 q3519
   have q3522 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3520 (@RankCircuits.Cash.Proof.aj ℝ q5 q3448 q3521)
   let q3523 := RankCircuits.Cash.Proof.node q3467 q3515
   have q3524 := @RankCircuits.Cash.Proof.aj ℝ q5 q3523 (RankCircuits.Cash.Proof.node q3448 q3521)
   have q3525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3467 q3515) q3522 q3524
   have q3526 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q3470 (RankCircuits.Cash.Proof.heqMul _ _ _ q3508 q3517) q3525
   have q3527 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1853 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3528 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1853 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3529 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1853) q2933 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1853) RankCircuits.Cash.Proof.z q2933 q3528 (@RankCircuits.Cash.Proof.azl ℝ q5 q2933)
   have q3530 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1849 q2931 q402 q3527 q3529
   have q3531 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2929 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3528 q3531 q134
   have q3533 := RankCircuits.Cash.L.negD _ _ 4 q3532 (RankCircuits.Cash.L.packD _ _ q3530)
   have q3534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1853) rfl
   have q3535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2929) rfl
   let q3536 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2929
   have q3537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3534 q3535 (@RankCircuits.Cash.Proof.aj ℝ q5 q1854 q3536)
   have q3538 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3537 q3533
   have q3539 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1854 q3536) RankCircuits.Cash.Proof.Kind.eq q3538
   have q3540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1853) rfl
   have q3541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2929) rfl
   let q3542 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1853
   let q3543 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q2929
   have q3544 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3540 q3541 (@RankCircuits.Cash.Proof.aj ℝ q5 q3542 q3543)
   have q3545 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3227 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3546 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3227 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3547 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3211)
   have q3548 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3546 q3547
   have q3549 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3223 q3210 q413 q3545 q3548
   have q3550 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3551 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q3227) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3211) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q3227) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q3211) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3546 q3550 q134
   have q3552 := RankCircuits.Cash.L.negD _ _ 4 q3551 (RankCircuits.Cash.L.packD _ _ q3549)
   have q3553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3227) rfl
   have q3554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3211) rfl
   let q3555 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3211
   have q3556 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3553 q3554 (@RankCircuits.Cash.Proof.aj ℝ q5 q3228 q3555)
   have q3557 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3556 q3552
   have q3558 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q3228 q3555) RankCircuits.Cash.Proof.Kind.eq q3557
   have q3559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3227) rfl
   have q3560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3211) rfl
   let q3561 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q3227
   let q3562 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q3211
   have q3563 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3559 q3560 (@RankCircuits.Cash.Proof.aj ℝ q5 q3561 q3562)
   have q3564 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3539 q3544) (RankCircuits.Cash.Proof.heqMul _ _ _ q3558 q3563) (@RankCircuits.Cash.Proof.left1 ℝ _ q3542 q3543 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q3561 q3562 q3543 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3543 q3562) (@RankCircuits.Cash.Proof.aj ℝ _ q3561 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q3542 _))
   let q3565 := RankCircuits.Cash.Proof.node q3543 q3562
   let q3566 := RankCircuits.Cash.Proof.node q3519 q3565
   have q3567 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3519 q3565) (@RankCircuits.Cash.Proof.aj ℝ q5 q3512 q3566)
   let q3568 := RankCircuits.Cash.Proof.node q3512 q3566
   have q3569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3567 (@RankCircuits.Cash.Proof.aj ℝ q5 q3561 q3568)
   let q3570 := RankCircuits.Cash.Proof.node q3561 q3568
   have q3571 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3569 (@RankCircuits.Cash.Proof.aj ℝ q5 q3448 q3570)
   have q3572 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3523 q3542) (RankCircuits.Cash.Proof.node q3448 q3570)
   have q3573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3523 q3542) q3571 q3572
   have q3574 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q3526 q3564 q3573
   have q3575 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1715 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3576 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1715 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3577 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1715) q1420 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1715) RankCircuits.Cash.Proof.z q1420 q3576 (@RankCircuits.Cash.Proof.azl ℝ q5 q1420)
   have q3578 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1712 q1422 q1434 q3575 q3577
   have q3579 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3576 q1446 q134
   have q3580 := RankCircuits.Cash.L.negD _ _ 4 q3579 (RankCircuits.Cash.L.packD _ _ q3578)
   have q3581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1715) rfl
   have q3582 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1419) rfl
   let q3583 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1419
   have q3584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3581 q3582 (@RankCircuits.Cash.Proof.aj ℝ q5 q1716 q3583)
   have q3585 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3584 q3580
   have q3586 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1716 q3583) RankCircuits.Cash.Proof.Kind.eq q3585
   have q3587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1715) rfl
   have q3588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1419) rfl
   let q3589 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1715
   let q3590 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1419
   have q3591 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3587 q3588 (@RankCircuits.Cash.Proof.aj ℝ q5 q3589 q3590)
   let q3592 := RankCircuits.Cash.Proof.node q3566 q3590
   have q3593 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3566 q3590) (@RankCircuits.Cash.Proof.aj ℝ q5 q3512 q3592)
   let q3594 := RankCircuits.Cash.Proof.node q3512 q3592
   have q3595 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3593 (@RankCircuits.Cash.Proof.aj ℝ q5 q3561 q3594)
   let q3596 := RankCircuits.Cash.Proof.node q3561 q3594
   have q3597 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3595 (@RankCircuits.Cash.Proof.aj ℝ q5 q3448 q3596)
   let q3598 := RankCircuits.Cash.Proof.node q3589 q3542
   have q3599 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3542 q3589) (@RankCircuits.Cash.Proof.aj ℝ q5 q3523 q3598)
   have q3600 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3523 q3598) (RankCircuits.Cash.Proof.node q3448 q3596)
   have q3601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3599 q3597 q3600
   have q3602 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q3574 (RankCircuits.Cash.Proof.heqMul _ _ _ q3586 q3591) q3601
   let q3603 := RankCircuits.Cash.Proof.node q3542 q3373
   have q3604 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3373 q3542) (@RankCircuits.Cash.Proof.aj ℝ q5 q3603 q3425)
   let q3605 := RankCircuits.Cash.Proof.node q3276 q3589
   let q3606 := RankCircuits.Cash.Proof.node q3603 q3425
   have q3607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3276 q3589) q3604 (@RankCircuits.Cash.Proof.aj ℝ q5 q3605 q3606)
   let q3608 := RankCircuits.Cash.Proof.node q3605 q3606
   have q3609 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3607 (@RankCircuits.Cash.Proof.aj ℝ q5 q3608 q3404)
   let q3610 := RankCircuits.Cash.Proof.node q3608 q3404
   have q3611 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3609 (@RankCircuits.Cash.Proof.aj ℝ q5 q3523 q3610)
   have q3612 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨2000000000, 0, 0⟩) (⟨0, 655360000, 0⟩) (⟨1344640000, 0, 0⟩) rfl
   let q3613 := RankCircuits.Cash.Proof.leaf ⟨1344640000, 0, 0⟩ q980
   have q3614 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3612 (@RankCircuits.Cash.Proof.aj ℝ q5 q3613 q3416)
   let q3615 := RankCircuits.Cash.Proof.node q3613 q3416
   have q3616 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3614 (@RankCircuits.Cash.Proof.aj ℝ q5 q3311 q3615)
   let q3617 := RankCircuits.Cash.Proof.node q3311 q3615
   have q3618 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3616 (@RankCircuits.Cash.Proof.aj ℝ q5 q3617 q3592)
   let q3619 := RankCircuits.Cash.Proof.node q605 q3561
   let q3620 := RankCircuits.Cash.Proof.node q3617 q3592
   have q3621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q605 q3561) q3618 (@RankCircuits.Cash.Proof.aj ℝ q5 q3619 q3620)
   let q3622 := RankCircuits.Cash.Proof.node q3619 q3620
   have q3623 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3621 (@RankCircuits.Cash.Proof.aj ℝ q5 q3622 q3289)
   let q3624 := RankCircuits.Cash.Proof.node q3306 q3448
   have q3625 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3306 q3448) (@RankCircuits.Cash.Proof.aj ℝ q5 q3624 q3413)
   let q3626 := RankCircuits.Cash.Proof.node q3624 q3413
   have q3627 := @RankCircuits.Cash.Proof.aj ℝ q5 q3626 (RankCircuits.Cash.Proof.node q3622 q3289)
   have q3628 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3625 q3623 q3627
   have q3629 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3611 q3628 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3631 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3467
   let q3632 := RankCircuits.Cash.Proof.node q3159 q3515
   have q3633 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3159 q3515) (@RankCircuits.Cash.Proof.aj ℝ q5 q3207 q3632)
   let q3634 := RankCircuits.Cash.Proof.node q3207 q3632
   have q3635 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3633 (@RankCircuits.Cash.Proof.aj ℝ q5 q3179 q3634)
   let q3636 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3467
   let q3637 := RankCircuits.Cash.Proof.node q3179 q3634
   have q3638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3631 q3635 (@RankCircuits.Cash.Proof.aj ℝ q5 q3636 q3637)
   have q3639 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3636 q3637) q3610
   have q3640 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3638 q3639
   have q3641 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨27725887599998059049238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q605
   let q3642 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨27725887599998059049238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q3643 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3641 (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q3642)
   have q3644 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3227 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q3645 := @RankCircuits.Cash.Proof.left1 ℝ _ q1758 q3234 q3561 RankCircuits.Cash.Proof.z q1758 q3644 (@RankCircuits.Cash.Proof.azr ℝ q5 q1758)
   let q3646 := RankCircuits.Cash.Proof.node q3208 q1758
   have q3647 := @RankCircuits.Cash.Proof.left1 ℝ _ q3208 q3238 q3561 q1758 q3646 q3645 (@RankCircuits.Cash.Proof.aj ℝ q5 q3208 q1758)
   let q3648 := RankCircuits.Cash.Proof.node q3149 q3642
   have q3649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3643 q3647 (@RankCircuits.Cash.Proof.aj ℝ q5 q3648 q3646)
   have q3650 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3211 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q3651 := @RankCircuits.Cash.Proof.right1 ℝ _ q3543 q3562 q3220 RankCircuits.Cash.Proof.z q3543 q3650 (@RankCircuits.Cash.Proof.azr ℝ q5 q3543)
   let q3652 := RankCircuits.Cash.Proof.node q3519 q3543
   have q3653 := @RankCircuits.Cash.Proof.right1 ℝ _ q3519 q3565 q3220 q3543 q3652 q3651 (@RankCircuits.Cash.Proof.aj ℝ q5 q3519 q3543)
   have q3654 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3653 (@RankCircuits.Cash.Proof.aj ℝ q5 q3652 q3590)
   let q3655 := RankCircuits.Cash.Proof.node q3652 q3590
   have q3656 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3654 (@RankCircuits.Cash.Proof.aj ℝ q5 q3617 q3655)
   have q3657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3649 q3656 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q3658 := RankCircuits.Cash.Proof.node q3617 q3655
   let q3659 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q3648 q3646) q3658
   let q3660 := RankCircuits.Cash.Proof.node q3235 q3289
   have q3661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3657 (@RankCircuits.Cash.Proof.aj ℝ q5 q3235 q3289) (@RankCircuits.Cash.Proof.aj ℝ q5 q3659 q3660)
   have q3662 := @RankCircuits.Cash.Proof.aj ℝ q5 q3626 (RankCircuits.Cash.Proof.node q3659 q3660)
   have q3663 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3661 q3662
   have q3664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3640 q3663 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3666 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3261 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3667 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3261 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3668 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q3261) q1831 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q3261) RankCircuits.Cash.Proof.z q1831 q3667 (@RankCircuits.Cash.Proof.azl ℝ q5 q1831)
   have q3669 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3258 q1829 q1006 q3666 q3668
   have q3670 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1827 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3667 q3670 q134
   have q3672 := RankCircuits.Cash.L.negD _ _ 4 q3671 (RankCircuits.Cash.L.packD _ _ q3669)
   have q3673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   have q3674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1827) rfl
   have q3675 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3673 q3674 (@RankCircuits.Cash.Proof.aj ℝ _ q3262 _)
   have q3676 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3675 q3672
   have q3677 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q3262 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1827)) RankCircuits.Cash.Proof.Kind.eq q3676
   have q3678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   have q3679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1827) rfl
   have q3680 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3678 q3679 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3681 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2927 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3682 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2927 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3683 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3224)
   have q3684 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3682 q3683
   have q3685 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2932 q3222 q407 q3681 q3684
   have q3686 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3687 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2927) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3224) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2927) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q3224) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3682 q3686 q134
   have q3688 := RankCircuits.Cash.L.negD _ _ 4 q3687 (RankCircuits.Cash.L.packD _ _ q3685)
   have q3689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2927) rfl
   have q3690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3224) rfl
   let q3691 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3224
   have q3692 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3689 q3690 (@RankCircuits.Cash.Proof.aj ℝ q5 q2928 q3691)
   have q3693 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3692 q3688
   have q3694 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2928 q3691) RankCircuits.Cash.Proof.Kind.eq q3693
   have q3695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2927) rfl
   have q3696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3224) rfl
   let q3697 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q2927
   let q3698 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q3224
   have q3699 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3695 q3696 (@RankCircuits.Cash.Proof.aj ℝ q5 q3697 q3698)
   have q3700 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3677 q3680) (RankCircuits.Cash.Proof.heqMul _ _ _ q3694 q3699) (@RankCircuits.Cash.Proof.right1 ℝ _ q3697 q3698 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q3698 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q3698) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q3697 _))
   have q3701 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q468
   let q3702 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q468) 1 RankCircuits.Cash.Proof.eps
   have q3703 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q3702 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3704 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3702 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3705 := @RankCircuits.Cash.Proof.left1 ℝ _ q2106 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q3702) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q3702) RankCircuits.Cash.Proof.z q2106 q3704 (@RankCircuits.Cash.Proof.azr ℝ q5 q2106)
   have q3706 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q3701 q2104 q382 q3703 q3705
   have q3707 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q3706)
   have q3708 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2102) rfl
   have q3709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1024, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3702) (@Eq.refl Bool true)
   let q3710 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q2102
   let q3711 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q3702
   have q3712 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3708 q3709 (@RankCircuits.Cash.Proof.aj ℝ q5 q3710 q3711)
   let q3714 := RankCircuits.Cash.Proof.node q2792 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2833)
   have q3715 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2792
   have q3716 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3717 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2864 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q2864 q3716 (@RankCircuits.Cash.Proof.azl ℝ q5 q2864)
   have q3718 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2815 q3717 (@RankCircuits.Cash.Proof.azl ℝ q5 q2864)
   have q3719 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q99 q2812 q2835 q590 q3715 q3718
   have q3720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q245) rfl
   have q3721 := @RankCircuits.Cash.L.weaken ℝ _ q2818 1 3 rfl (RankCircuits.Cash.L.refute _ _ q2853)
   have q3722 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q3720 q3721
   have q3723 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q3724 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2832 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3725 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2833 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2864 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3723 q3724 q134
   have q3726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2819 q3725 q134
   have q3728 := fun (q3713 : RankCircuits.Cash.L.D q3714 3) => @RankCircuits.Cash.L.orClash ℝ _ q2831 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2791) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q2864)) RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq q3719 q3722 (RankCircuits.Cash.L.negD _ _ _ q3726 q3713)
   have q3729 := @RankCircuits.Cash.L.unpackD ℝ q5 q3714 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3728)
   let q3730 := RankCircuits.Cash.Proof.node q3710 q2833
   have q3731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3710 q2833) (@RankCircuits.Cash.Proof.aj ℝ q5 q3730 q3711)
   let q3732 := RankCircuits.Cash.Proof.node q3730 q3711
   have q3733 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3732
   have q3734 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3731 q3733
   have q3735 := @RankCircuits.Cash.Proof.aj ℝ q5 q2792 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3732)
   have q3736 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3734 q3735
   have q3737 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3707 q3712) q3729 q3736
   let q3738 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q3261
   have q3739 := @RankCircuits.Cash.Proof.ajs ℝ q5 q3738 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q3740 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q1827
   let q3741 := RankCircuits.Cash.Proof.node q3740 q3698
   let q3742 := RankCircuits.Cash.Proof.node q3741 q3730
   have q3743 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3741 q3730) (@RankCircuits.Cash.Proof.aj ℝ q5 q3742 q3711)
   let q3744 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3738
   let q3745 := RankCircuits.Cash.Proof.node q3742 q3711
   have q3746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3739 q3743 (@RankCircuits.Cash.Proof.aj ℝ q5 q3744 q3745)
   have q3747 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2792 q3697) (RankCircuits.Cash.Proof.node q3744 q3745)
   have q3748 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3697 q2792) q3746 q3747
   have q3749 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q3700 q3737 q3748
   let q3751 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1107 q3048) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2246)
   have q3752 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3047 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1110 q3752 q134
   have q3754 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2246)
   have q3755 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3753 q3754
   have q3756 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q3044 q1101 q2245 q388 (@RankCircuits.Cash.Proof.ajs ℝ q5 q3048 q1107) q3755
   have q3757 := @RankCircuits.Cash.L.weaken ℝ _ q460 1 3 rfl (RankCircuits.Cash.L.refute _ _ q494)
   have q3759 := fun (q3750 : RankCircuits.Cash.L.D q3751 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3756 q3757 (@RankCircuits.Cash.L.negD ℝ _ q3751 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q1107 q3048 q1112 _ _ _ _ q1223 q3051 q134) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q2246 _ _ (@Eq.refl Bool true)) q134) q3750)
   have q3760 := @RankCircuits.Cash.L.unpackD ℝ q5 q3751 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3759)
   have q3761 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2246) rfl
   have q3762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q3763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3047) rfl
   have q3764 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3762 q3763 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q3765 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q1106
   let q3766 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q3047
   let q3767 := RankCircuits.Cash.Proof.node q3765 q3766
   let q3768 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q2246
   have q3769 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3764 q3761 (@RankCircuits.Cash.Proof.aj ℝ q5 q3767 q3768)
   let q3771 := RankCircuits.Cash.Proof.node q2172 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2210) q641)
   have q3772 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q3773 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2210
   have q3774 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q5 q3773)
   have q3775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3772 q3774 (@RankCircuits.Cash.Proof.azl ℝ q5 q3773)
   have q3776 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2167 q29 q2209 q674 (@RankCircuits.Cash.Proof.aj ℝ q5 q2172 q641) q3775
   have q3777 := @RankCircuits.Cash.L.weaken ℝ _ q673 1 3 rfl (RankCircuits.Cash.L.refute _ _ q691)
   have q3778 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3779 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3780 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2210) q641 q3773 q236 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3779 q1357 q134
   have q3781 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3778 q3780 q134
   have q3783 := fun (q3770 : RankCircuits.Cash.L.D q3771 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3776 q3777 (RankCircuits.Cash.L.negD _ _ _ q3781 q3770)
   have q3784 := @RankCircuits.Cash.L.unpackD ℝ q5 q3771 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3783)
   have q3785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048000000000, 0⟩) (⟨0, 2048000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2171) rfl
   have q3786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048000000000, 0⟩) (⟨2048000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2210) rfl
   have q3787 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048000000000, 0⟩) (⟨0, 2048000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q3788 := RankCircuits.Cash.Proof.leaf ⟨2048000000000, 0, 0⟩ q2210
   let q3789 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000000000, 0⟩ q231
   have q3790 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3786 q3787 (@RankCircuits.Cash.Proof.aj ℝ q5 q3788 q3789)
   let q3791 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000000000, 0⟩ q2171
   have q3792 := @RankCircuits.Cash.Proof.aj ℝ q5 q3791 (RankCircuits.Cash.Proof.node q3788 q3789)
   have q3793 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3785 q3790 q3792
   let q3794 := RankCircuits.Cash.Proof.node q3768 q3788
   have q3795 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3768 q3788) (@RankCircuits.Cash.Proof.aj ℝ q5 q3794 q3789)
   let q3796 := RankCircuits.Cash.Proof.node q3794 q3789
   have q3797 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3795 (@RankCircuits.Cash.Proof.aj ℝ q5 q3767 q3796)
   have q3798 := @RankCircuits.Cash.Proof.aj ℝ q5 q3791 (RankCircuits.Cash.Proof.node q3767 q3796)
   have q3799 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3797 q3798
   have q3800 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3760 q3769) (RankCircuits.Cash.Proof.heqMul _ _ _ q3784 q3793) q3799
   let q3802 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q823 q179) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2671)
   have q3803 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3804 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q822) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) q823 q179 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3803 q175 q134
   have q3805 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2671)
   have q3806 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3804 q3805
   have q3807 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q818 q84 q2670 q53 (@RankCircuits.Cash.Proof.aj ℝ q5 q823 q179) q3806
   have q3808 := @RankCircuits.Cash.L.weaken ℝ _ q51 1 3 rfl (RankCircuits.Cash.L.refute _ _ q200)
   have q3809 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2671 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3810 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3811 := @RankCircuits.Cash.Proof.both ℝ _ q823 q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q822) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q174) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3810 q177 q134
   have q3812 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3811 q3809 q134
   have q3814 := fun (q3801 : RankCircuits.Cash.L.D q3802 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3807 q3808 (RankCircuits.Cash.L.negD _ _ _ q3812 q3801)
   have q3815 := @RankCircuits.Cash.L.unpackD ℝ q5 q3802 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3814)
   have q3816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 319999999999984, 0⟩) (⟨319999999999984, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2671) rfl
   have q3817 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319999999999984, 0⟩) (⟨0, 319999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) rfl
   have q3818 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319999999999984, 0⟩) (⟨0, 319999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   let q3819 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999984, 0⟩ q822
   let q3820 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999984, 0⟩ q174
   have q3821 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3817 q3818 (@RankCircuits.Cash.Proof.aj ℝ q5 q3819 q3820)
   let q3822 := RankCircuits.Cash.Proof.node q3819 q3820
   let q3823 := RankCircuits.Cash.Proof.leaf ⟨319999999999984, 0, 0⟩ q2671
   have q3824 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3821 q3816 (@RankCircuits.Cash.Proof.aj ℝ q5 q3822 q3823)
   let q3825 := RankCircuits.Cash.Proof.node q3794 q3823
   have q3826 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3794 q3823) (@RankCircuits.Cash.Proof.aj ℝ q5 q3825 q3789)
   let q3827 := RankCircuits.Cash.Proof.node q3825 q3789
   have q3828 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3826 (@RankCircuits.Cash.Proof.aj ℝ q5 q3767 q3827)
   let q3829 := RankCircuits.Cash.Proof.node q3822 q3791
   have q3830 := @RankCircuits.Cash.Proof.aj ℝ q5 q3829 (RankCircuits.Cash.Proof.node q3767 q3827)
   have q3831 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3791 q3822) q3828 q3830
   have q3832 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q3800 (RankCircuits.Cash.Proof.heqMul _ _ _ q3815 q3824) q3831
   let q3833 := RankCircuits.Cash.Proof.node q3697 q3767
   have q3834 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3697 q3767) (@RankCircuits.Cash.Proof.aj ℝ q5 q2792 q3833)
   let q3835 := RankCircuits.Cash.Proof.node q3742 q3825
   let q3836 := RankCircuits.Cash.Proof.node q3789 q3711
   have q3837 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3742 q3825) (@RankCircuits.Cash.Proof.ajs ℝ q5 q3711 q3789) (@RankCircuits.Cash.Proof.aj ℝ q5 q3835 q3836)
   let q3838 := RankCircuits.Cash.Proof.node q3835 q3836
   have q3839 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3837 (@RankCircuits.Cash.Proof.aj ℝ q5 q3744 q3838)
   let q3840 := RankCircuits.Cash.Proof.node q2792 q3833
   let q3841 := RankCircuits.Cash.Proof.node q3744 q3838
   have q3842 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3834 q3839 (@RankCircuits.Cash.Proof.aj ℝ q5 q3840 q3841)
   have q3843 := @RankCircuits.Cash.Proof.aj ℝ q5 q3829 (RankCircuits.Cash.Proof.node q3840 q3841)
   have q3844 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3842 q3843
   have q3845 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q3749 q3832 q3844
   have q3848 := fun (q3846 : RankCircuits.Cash.L.D q160 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q113 q115 q164 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q87) q119 q148 (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q149 q156
     (@RankCircuits.Cash.L.negD ℝ _ q160 _ 1 q159 q3846)) rfl
   have q3849 := RankCircuits.Cash.L.negD _ _ _ q159 (RankCircuits.Cash.L.refute _ _ q3848)
   have q3850 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 39⟩ q152)) RankCircuits.Cash.Proof.Kind.ge q3849
   have q3851 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨399999999999972000, 0, 0⟩) rfl
   have q3852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨399999999999972000, 0, 0⟩) (⟨0, 399999999999972000, 0⟩) q150 rfl
   have q3853 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨399999999999972000, 0, 0⟩) (⟨9999999999999300, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
   have q3854 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3852 q3853 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q3855 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3850 q3851 q3854
   have q3856 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q2873 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3857 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2873 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3858 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3280)
   have q3859 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3857 q3858
   have q3860 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2870 q3279 q653 q3856 q3859
   have q3861 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3862 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2873) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3280) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2873) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q3280) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3857 q3861 q134
   have q3863 := RankCircuits.Cash.L.negD _ _ 4 q3862 (RankCircuits.Cash.L.packD _ _ q3860)
   have q3864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q3865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3280) rfl
   let q3866 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3280
   have q3867 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3864 q3865 (@RankCircuits.Cash.Proof.aj ℝ q5 q2874 q3866)
   have q3868 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3867 q3863
   have q3869 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q2874 q3866) RankCircuits.Cash.Proof.Kind.eq q3868
   have q3870 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000000000, 0⟩) (⟨0, 128000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q3871 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128000000000, 0⟩) (⟨64000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3280) rfl
   let q3872 := RankCircuits.Cash.Proof.leaf ⟨0, 128000000000, 0⟩ q2873
   let q3873 := RankCircuits.Cash.Proof.leaf ⟨64000000000, 0, 0⟩ q3280
   have q3874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3870 q3871 (@RankCircuits.Cash.Proof.aj ℝ q5 q3872 q3873)
   have q3877 := fun (q3875 : RankCircuits.Cash.L.D q237 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q28 q29 q230 q235 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q5 q27) (@RankCircuits.Cash.L.topD ℝ q5 q26)
     (RankCircuits.Cash.L.packD _ _ q228) q3875 rfl
   have q3878 := @RankCircuits.Cash.L.unpackD ℝ q5 q237 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3877)
   have q3879 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 19999999999999, 0⟩) (⟨0, 19999999999999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
   have q3880 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 19999999999999, 0⟩) (⟨19999999999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q3881 := RankCircuits.Cash.Proof.leaf ⟨0, 19999999999999, 0⟩ q233
   let q3882 := RankCircuits.Cash.Proof.leaf ⟨19999999999999, 0, 0⟩ q231
   have q3883 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3879 q3880 (@RankCircuits.Cash.Proof.aj ℝ q5 q3881 q3882)
   have q3884 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3869 q3874) (RankCircuits.Cash.Proof.heqMul _ _ _ q3878 q3883) (@RankCircuits.Cash.Proof.right1 ℝ _ q3881 q3882 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q3872 q3873 q3882 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3873 q3882) (@RankCircuits.Cash.Proof.aj ℝ _ q3872 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q3881 _))
   have q3885 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1991 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3886 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1991 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q3887 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3702)
   have q3888 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3886 q3887
   have q3889 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1987 q3701 q380 q3885 q3888
   have q3890 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3702 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3891 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1991) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3702) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1991) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q3702) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3886 q3890 q134
   have q3892 := RankCircuits.Cash.L.negD _ _ 4 q3891 (RankCircuits.Cash.L.packD _ _ q3889)
   have q3893 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1991) rfl
   have q3894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3702) rfl
   let q3895 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q3702
   have q3896 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3893 q3894 (@RankCircuits.Cash.Proof.aj ℝ q5 q1992 q3895)
   have q3897 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q3896 q3892
   have q3898 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1992 q3895) RankCircuits.Cash.Proof.Kind.eq q3897
   have q3899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1991) rfl
   have q3900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3702) rfl
   let q3901 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q1991
   let q3902 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q3702
   have q3903 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3899 q3900 (@RankCircuits.Cash.Proof.aj ℝ q5 q3901 q3902)
   have q3904 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q3884 (RankCircuits.Cash.Proof.heqMul _ _ _ q3898 q3903) (@RankCircuits.Cash.Proof.both ℝ _ q3881 _ q3901 q3902 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q3881 q3901) (@RankCircuits.Cash.Proof.left1 ℝ _ q3872 _ q3902 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q3902) (@RankCircuits.Cash.Proof.aj ℝ _ q3872 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q3905 := RankCircuits.Cash.Proof.leaf ⟨9999999999999300, 0, 0⟩ q152
   let q3906 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q3873 q3882) q3902
   let q3907 := RankCircuits.Cash.Proof.node q3905 q3906
   have q3908 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999972000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3907
   have q3909 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3905 q3906) q3908
   let q3910 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999972000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3907
   have q3911 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3909 (@RankCircuits.Cash.Proof.aj ℝ q5 q3872 q3910)
   let q3912 := RankCircuits.Cash.Proof.node q3881 q3901
   have q3913 := @RankCircuits.Cash.Proof.aj ℝ q5 q3912 (RankCircuits.Cash.Proof.node q3872 q3910)
   have q3914 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3911 q3913
   have q3915 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q3855 q3904 q3914
   let q3917 := RankCircuits.Cash.Proof.node q730 (RankCircuits.Cash.Proof.node q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1527))
   have q3918 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q729 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3919 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1527)
   have q3920 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1110 q3919
   have q3921 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3918 q3920 q3919
   have q3922 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q725 q1101 q1525 q306 (@RankCircuits.Cash.Proof.aj ℝ q5 q730 q1107) q3921
   have q3923 := @RankCircuits.Cash.L.weaken ℝ _ q305 1 3 rfl (RankCircuits.Cash.L.refute _ _ q344)
   have q3924 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q729 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3925 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1527 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3926 := @RankCircuits.Cash.Proof.both ℝ _ q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1527) q1112 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q1527) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1223 q3925 q134
   have q3927 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3924 q3926 q134
   have q3929 := fun (q3916 : RankCircuits.Cash.L.D q3917 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3922 q3923 (RankCircuits.Cash.L.negD _ _ _ q3927 q3916)
   have q3930 := @RankCircuits.Cash.L.unpackD ℝ q5 q3917 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3929)
   have q3931 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q729) rfl
   have q3932 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q3933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1527) rfl
   let q3934 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q1106
   let q3935 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q1527
   have q3936 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3932 q3933 (@RankCircuits.Cash.Proof.aj ℝ q5 q3934 q3935)
   let q3937 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q729
   have q3938 := @RankCircuits.Cash.Proof.aj ℝ q5 q3937 (RankCircuits.Cash.Proof.node q3934 q3935)
   have q3939 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3931 q3936 q3938
   let q3941 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2957 q1107) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1376)
   have q3942 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2956 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3943 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2956) q1112 q2957 q1107 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3942 q1110 q134
   have q3944 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1376)
   have q3945 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3943 q3944
   have q3946 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2952 q1101 q1374 q318 (@RankCircuits.Cash.Proof.aj ℝ q5 q2957 q1107) q3945
   have q3947 := @RankCircuits.Cash.L.weaken ℝ _ q317 1 3 rfl (RankCircuits.Cash.L.refute _ _ q336)
   have q3948 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1376 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q3949 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2956 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3950 := @RankCircuits.Cash.Proof.both ℝ _ q2957 q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2956) q1112 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3949 q1223 q134
   have q3951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3950 q3948 q134
   have q3953 := fun (q3940 : RankCircuits.Cash.L.D q3941 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3946 q3947 (RankCircuits.Cash.L.negD _ _ _ q3951 q3940)
   have q3954 := @RankCircuits.Cash.L.unpackD ℝ q5 q3941 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3953)
   have q3955 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1376) rfl
   have q3956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2956) rfl
   have q3957 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q3958 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q2956
   let q3959 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q1106
   have q3960 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3956 q3957 (@RankCircuits.Cash.Proof.aj ℝ q5 q3958 q3959)
   let q3961 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q1376
   have q3962 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3958 q3959) q3961
   have q3963 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3960 q3955 q3962
   have q3964 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 2048, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 10240, 0⟩) rfl
   let q3965 := RankCircuits.Cash.Proof.leaf ⟨0, 10240, 0⟩ q1106
   have q3966 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3964 (@RankCircuits.Cash.Proof.aj ℝ q5 q3958 q3965)
   let q3967 := RankCircuits.Cash.Proof.node q3958 q3965
   let q3968 := RankCircuits.Cash.Proof.node q3935 q3961
   have q3969 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3966 (@RankCircuits.Cash.Proof.aj ℝ q5 q3935 q3961) (@RankCircuits.Cash.Proof.aj ℝ q5 q3967 q3968)
   have q3970 := @RankCircuits.Cash.Proof.aj ℝ q5 q3937 (RankCircuits.Cash.Proof.node q3967 q3968)
   have q3971 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3969 q3970
   have q3972 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3930 q3939) (RankCircuits.Cash.Proof.heqMul _ _ _ q3954 q3963) q3971
   let q3973 := RankCircuits.Cash.Proof.node q3907 q3968
   have q3974 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999972000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3973
   have q3975 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3907 q3968) q3974
   let q3976 := RankCircuits.Cash.Proof.node q3872 q3967
   let q3977 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999972000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3973
   have q3978 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3872 q3967) q3975 (@RankCircuits.Cash.Proof.aj ℝ q5 q3976 q3977)
   have q3979 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3937 q3912) (RankCircuits.Cash.Proof.node q3976 q3977)
   have q3980 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3912 q3937) q3978 q3979
   have q3981 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q3915 q3972 q3980
   have q3982 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨512, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 9728, 0⟩) rfl
   let q3983 := RankCircuits.Cash.Proof.leaf ⟨0, 9728, 0⟩ q1106
   have q3984 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3982 (@RankCircuits.Cash.Proof.aj ℝ q5 q3983 q3766)
   let q3985 := RankCircuits.Cash.Proof.node q3697 q3958
   let q3986 := RankCircuits.Cash.Proof.node q3983 q3766
   have q3987 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3697 q3958) q3984 (@RankCircuits.Cash.Proof.aj ℝ q5 q3985 q3986)
   let q3988 := RankCircuits.Cash.Proof.node q2792 q3872
   let q3989 := RankCircuits.Cash.Proof.node q3985 q3986
   have q3990 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2792 q3872) q3987 (@RankCircuits.Cash.Proof.aj ℝ q5 q3988 q3989)
   have q3991 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3702 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q3992 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 2048000000000, 0⟩) (⟨19999999999999, 0, 0⟩) (⟨17951999999999, 0, 0⟩) rfl
   let q3993 := RankCircuits.Cash.Proof.leaf ⟨17951999999999, 0, 0⟩ q231
   have q3994 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3992 (@RankCircuits.Cash.Proof.aj ℝ q5 q3873 q3993)
   let q3995 := RankCircuits.Cash.Proof.node q3873 q3993
   have q3996 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3994 q3991 (@RankCircuits.Cash.Proof.azr ℝ q5 q3995)
   have q3997 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3996 (@RankCircuits.Cash.Proof.aj ℝ q5 q3905 q3995)
   let q3998 := RankCircuits.Cash.Proof.node q3905 q3995
   have q3999 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3997 (@RankCircuits.Cash.Proof.aj ℝ q5 q3998 q3968)
   let q4000 := RankCircuits.Cash.Proof.node q3998 q3968
   have q4001 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3999 (@RankCircuits.Cash.Proof.aj ℝ q5 q3835 q4000)
   have q4002 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
     (⟨0, 399999999999972000, 0⟩) (⟨0, 399999999999971998, 0⟩) rfl
   have q4003 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999971998, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3738
   have q4004 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4002 q4003
   let q4005 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 399999999999971998, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q3738
   let q4006 := RankCircuits.Cash.Proof.node q3835 q4000
   have q4007 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4004 q4001 (@RankCircuits.Cash.Proof.aj ℝ q5 q4005 q4006)
   have q4008 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3990 q4007 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q4009 := RankCircuits.Cash.Proof.node q3937 q3822
   let q4010 := RankCircuits.Cash.Proof.node q3912 q3791
   have q4011 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3822 q3937) (@RankCircuits.Cash.Proof.ajs ℝ q5 q3791 q3912) (@RankCircuits.Cash.Proof.aj ℝ q5 q4009 q4010)
   have q4012 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4009 q4010) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q3988 q3989) (RankCircuits.Cash.Proof.node q4005 q4006))
   have q4013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4011 q4008 q4012
   have q4014 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q3845 q3981 q4013
   have q4015 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3937
   let q4016 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3937
   have q4017 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4015 (@RankCircuits.Cash.Proof.aj ℝ q5 q4016 q3467)
   let q4018 := RankCircuits.Cash.Proof.node q4016 q3467
   have q4019 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4017 (@RankCircuits.Cash.Proof.aj ℝ q5 q4018 q3822)
   have q4020 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4018 q3822) q3637
   have q4021 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4019 q4020
   let q4022 := RankCircuits.Cash.Proof.node q3589 q3881
   have q4023 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3589 q3881) (@RankCircuits.Cash.Proof.aj ℝ q5 q3276 q4022)
   let q4024 := RankCircuits.Cash.Proof.node q3276 q4022
   let q4025 := RankCircuits.Cash.Proof.node q3606 q3901
   have q4026 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4023 (@RankCircuits.Cash.Proof.aj ℝ q5 q3606 q3901) (@RankCircuits.Cash.Proof.aj ℝ q5 q4024 q4025)
   have q4027 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4024 q4025) (RankCircuits.Cash.Proof.node q3791 q3404)
   have q4028 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4026 (@RankCircuits.Cash.Proof.ajs ℝ q5 q3404 q3791) q4027
   have q4029 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4021 q4028 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4030 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨27725887599998059049238562, 0, 0⟩) (⟨0, 399999999999971998, 0⟩) (⟨27725887199998059049266564, 0, 0⟩) rfl
   have q4031 := @RankCircuits.Cash.Proof.aj ℝ q5 q605 (RankCircuits.Cash.Proof.leaf ⟨27725887199998059049266564, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4032 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4030 q4031
   let q4033 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨27725887199998059049266564, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4034 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4032 (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q4033)
   let q4035 := RankCircuits.Cash.Proof.node q3149 q4033
   have q4036 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4034 (@RankCircuits.Cash.Proof.aj ℝ q5 q4035 q3646)
   have q4037 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3261 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
   have q4038 := @RankCircuits.Cash.Proof.left0 ℝ _ q3277 q3310 q3738 RankCircuits.Cash.Proof.z q3310 q4037 (@RankCircuits.Cash.Proof.azl ℝ q5 q3310)
   let q4039 := RankCircuits.Cash.Proof.node q3310 q3615
   have q4040 := @RankCircuits.Cash.Proof.left0 ℝ _ q3311 q3615 q3738 q3310 q4039 q4038 (@RankCircuits.Cash.Proof.aj ℝ q5 q3310 q3615)
   have q4041 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4040 (@RankCircuits.Cash.Proof.aj ℝ q5 q4039 q3655)
   have q4042 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4036 q4041 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4043 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3224 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q4044 := @RankCircuits.Cash.Proof.right1 ℝ _ q3740 q3698 q3235 RankCircuits.Cash.Proof.z q3740 q4043 (@RankCircuits.Cash.Proof.azr ℝ q5 q3740)
   let q4045 := RankCircuits.Cash.Proof.node q3740 q3730
   have q4046 := @RankCircuits.Cash.Proof.right0 ℝ _ q3741 q3730 q3235 q3740 q4045 q4044 (@RankCircuits.Cash.Proof.aj ℝ q5 q3740 q3730)
   have q4047 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4046 (@RankCircuits.Cash.Proof.aj ℝ q5 q4045 q3825)
   have q4048 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3280 (⟨0, 64000000000, 0⟩) (⟨64000000000, 0, 0⟩) rfl
   have q4049 := @RankCircuits.Cash.Proof.right0 ℝ _ q3873 q3993 q3289 RankCircuits.Cash.Proof.z q3993 q4048 (@RankCircuits.Cash.Proof.azl ℝ q5 q3993)
   let q4050 := RankCircuits.Cash.Proof.node q3905 q3993
   have q4051 := @RankCircuits.Cash.Proof.right1 ℝ _ q3905 q3995 q3289 q3993 q4050 q4049 (@RankCircuits.Cash.Proof.aj ℝ q5 q3905 q3993)
   have q4052 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4051 (@RankCircuits.Cash.Proof.aj ℝ q5 q4050 q3968)
   have q4053 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4047 q4052 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4054 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4042 q4053 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q4055 := RankCircuits.Cash.Proof.node q3448 q3988
   have q4056 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3448 q3988) (@RankCircuits.Cash.Proof.aj ℝ q5 q3306 q4055)
   let q4057 := RankCircuits.Cash.Proof.node q3413 q3986
   have q4058 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3413 q3986) (@RankCircuits.Cash.Proof.aj ℝ q5 q3985 q4057)
   let q4059 := RankCircuits.Cash.Proof.node q3306 q4055
   let q4060 := RankCircuits.Cash.Proof.node q3985 q4057
   have q4061 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4056 q4058 (@RankCircuits.Cash.Proof.aj ℝ q5 q4059 q4060)
   have q4062 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4059 q4060) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4035 q3646) (RankCircuits.Cash.Proof.node q4039 q3655))
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4045 q3825) (RankCircuits.Cash.Proof.node q4050 q3968)))
   have q4063 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4061 q4054 q4062
   have q4064 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4029 q4063 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4066 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨0, 639999999999968, 0⟩) (⟨0, 319999999999984, 0⟩) (⟨0, 959999999999952, 0⟩) rfl
   let q4067 := RankCircuits.Cash.Proof.leaf ⟨0, 959999999999952, 0⟩ q174
   have q4068 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4066 (@RankCircuits.Cash.Proof.aj ℝ q5 q4067 q2689)
   let q4069 := RankCircuits.Cash.Proof.node q3104 q3819
   let q4070 := RankCircuits.Cash.Proof.node q4067 q2689
   have q4071 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3104 q3819) q4068 (@RankCircuits.Cash.Proof.aj ℝ q5 q4069 q4070)
   let q4072 := RankCircuits.Cash.Proof.node q4069 q4070
   have q4073 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4071 (@RankCircuits.Cash.Proof.aj ℝ q5 q4018 q4072)
   let q4074 := RankCircuits.Cash.Proof.node q2730 q3159
   have q4075 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2730 q3159) (@RankCircuits.Cash.Proof.aj ℝ q5 q4074 q3515)
   let q4076 := RankCircuits.Cash.Proof.node q4074 q3515
   have q4077 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4075 (@RankCircuits.Cash.Proof.aj ℝ q5 q3207 q4076)
   let q4078 := RankCircuits.Cash.Proof.node q3207 q4076
   have q4079 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4077 (@RankCircuits.Cash.Proof.aj ℝ q5 q3179 q4078)
   have q4080 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4073 q4079 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q4081 := RankCircuits.Cash.Proof.node q2755 q3881
   have q4082 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2755 q3881) (@RankCircuits.Cash.Proof.aj ℝ q5 q3589 q4081)
   let q4083 := RankCircuits.Cash.Proof.node q3589 q4081
   have q4084 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4082 (@RankCircuits.Cash.Proof.aj ℝ q5 q3276 q4083)
   let q4085 := RankCircuits.Cash.Proof.node q3276 q4083
   have q4086 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4084 (@RankCircuits.Cash.Proof.aj ℝ q5 q4085 q4025)
   let q4087 := RankCircuits.Cash.Proof.node q2890 q3791
   have q4088 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2890 q3791) (@RankCircuits.Cash.Proof.aj ℝ q5 q3062 q4087)
   let q4089 := RankCircuits.Cash.Proof.node q3404 q540
   have q4090 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q540 q3404) (@RankCircuits.Cash.Proof.aj ℝ q5 q3082 q4089)
   let q4091 := RankCircuits.Cash.Proof.node q3082 q4089
   have q4092 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4090 (@RankCircuits.Cash.Proof.aj ℝ q5 q3040 q4091)
   let q4093 := RankCircuits.Cash.Proof.node q3062 q4087
   let q4094 := RankCircuits.Cash.Proof.node q3040 q4091
   have q4095 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4088 q4092 (@RankCircuits.Cash.Proof.aj ℝ q5 q4093 q4094)
   have q4096 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4086 q4095 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4097 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4080 q4096 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4098 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2646 (⟨40960000, 0, 0⟩) (⟨0, 40960000, 0⟩) rfl
   have q4099 := @RankCircuits.Cash.Proof.left0 ℝ _ q2653 q2684 q3306 RankCircuits.Cash.Proof.z q2684 q4098 (@RankCircuits.Cash.Proof.azl ℝ q5 q2684)
   have q4100 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2735 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
   have q4101 := @RankCircuits.Cash.Proof.left1 ℝ _ q2731 q2756 q3448 RankCircuits.Cash.Proof.z q2731 q4100 (@RankCircuits.Cash.Proof.azr ℝ q5 q2731)
   let q4102 := RankCircuits.Cash.Proof.node q2731 q2775
   have q4103 := @RankCircuits.Cash.Proof.left0 ℝ _ q2907 q2775 q3448 q2731 q4102 q4101 (@RankCircuits.Cash.Proof.aj ℝ q5 q2731 q2775)
   have q4104 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2873 (⟨128000000000, 0, 0⟩) (⟨0, 128000000000, 0⟩) rfl
   have q4105 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2791) q2866 q2792 RankCircuits.Cash.Proof.z q2866 q2815 (@RankCircuits.Cash.Proof.azl ℝ q5 q2866)
   have q4106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4105 q4104 (@RankCircuits.Cash.Proof.azr ℝ q5 q2866)
   have q4107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4103 q4106 (@RankCircuits.Cash.Proof.aj ℝ q5 q4102 q2866)
   have q4108 := @RankCircuits.Cash.Proof.aj ℝ q5 q2684 (RankCircuits.Cash.Proof.node q4102 q2866)
   have q4109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4099 q4107 q4108
   have q4110 := @RankCircuits.Cash.Proof.left0 ℝ _ q578 q3028 q3413 RankCircuits.Cash.Proof.z q3028 q607 (@RankCircuits.Cash.Proof.azl ℝ q5 q3028)
   let q4111 := RankCircuits.Cash.Proof.node q3001 q3028
   have q4112 := @RankCircuits.Cash.Proof.left1 ℝ _ q3001 (RankCircuits.Cash.Proof.node q578 q3028) q3413 q3028 q4111 q4110 (@RankCircuits.Cash.Proof.aj ℝ q5 q3001 q3028)
   have q4113 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 19968, 0⟩) (⟨0, 9728, 0⟩) (⟨0, 29696, 0⟩) rfl
   have q4114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3047 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q4115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4113 q4114 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let q4116 := RankCircuits.Cash.Proof.leaf ⟨0, 29696, 0⟩ q1106
   have q4117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4115 (@RankCircuits.Cash.Proof.aj ℝ q5 q4116 q3083)
   let q4118 := RankCircuits.Cash.Proof.node q4116 q3083
   have q4119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4112 q4117 (@RankCircuits.Cash.Proof.aj ℝ q5 q4111 q4118)
   have q4120 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2927 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q4121 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2956 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
   have q4122 := @RankCircuits.Cash.Proof.left0 ℝ _ q2963 q2979 q3958 RankCircuits.Cash.Proof.z q2979 q4121 (@RankCircuits.Cash.Proof.azl ℝ q5 q2979)
   have q4123 := @RankCircuits.Cash.Proof.both ℝ _ q2945 (RankCircuits.Cash.Proof.node q2963 q2979) q3697 q3958 RankCircuits.Cash.Proof.z q2979 q2979 q4120 q4122 (@RankCircuits.Cash.Proof.azl ℝ q5 q2979)
   have q4124 := @RankCircuits.Cash.Proof.aj ℝ q5 q2979 (RankCircuits.Cash.Proof.node q4111 q4118)
   have q4125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4123 q4119 q4124
   have q4126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4109 q4125 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4127 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 640000, 0⟩) (⟨1344640000, 0, 0⟩) (⟨1344000000, 0, 0⟩) rfl
   have q4128 := @RankCircuits.Cash.Proof.right0 ℝ _ q2795 q3405 q2816 RankCircuits.Cash.Proof.z q3405 q3376 (@RankCircuits.Cash.Proof.azl ℝ q5 q3405)
   let q4129 := RankCircuits.Cash.Proof.leaf ⟨1344000000, 0, 0⟩ q980
   have q4130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4127 q4128 (@RankCircuits.Cash.Proof.aj ℝ q5 q4129 q3405)
   let q4131 := RankCircuits.Cash.Proof.node q4129 q3405
   have q4132 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4130 (@RankCircuits.Cash.Proof.aj ℝ q5 q3310 q4131)
   have q4133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2929 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q4134 := @RankCircuits.Cash.Proof.right1 ℝ _ q3519 q3543 q2948 RankCircuits.Cash.Proof.z q3519 q4133 (@RankCircuits.Cash.Proof.azr ℝ q5 q3519)
   let q4135 := RankCircuits.Cash.Proof.node q3519 q3590
   have q4136 := @RankCircuits.Cash.Proof.right0 ℝ _ q3652 q3590 q2948 q3519 q4135 q4134 (@RankCircuits.Cash.Proof.aj ℝ q5 q3519 q3590)
   let q4137 := RankCircuits.Cash.Proof.node q3310 q4131
   have q4138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4132 q4136 (@RankCircuits.Cash.Proof.aj ℝ q5 q4137 q4135)
   have q4139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2953 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
   have q4140 := @RankCircuits.Cash.Proof.right0 ℝ _ q3149 q4033 q2964 RankCircuits.Cash.Proof.z q4033 q4139 (@RankCircuits.Cash.Proof.azl ℝ q5 q4033)
   have q4141 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2970 (⟨0, 8000000000, 0⟩) (⟨8000000000, 0, 0⟩) rfl
   have q4142 := @RankCircuits.Cash.Proof.right0 ℝ _ q3208 q1758 q2980 RankCircuits.Cash.Proof.z q1758 q4141 (@RankCircuits.Cash.Proof.azl ℝ q5 q1758)
   have q4143 := @RankCircuits.Cash.Proof.both ℝ _ q2964 q2980 q4035 q3646 q4033 q1758 (RankCircuits.Cash.Proof.node q4033 q1758) q4140 q4142 (@RankCircuits.Cash.Proof.aj ℝ q5 q4033 q1758)
   let q4144 := RankCircuits.Cash.Proof.node q4137 q4135
   have q4145 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4033 q1758) q4144
   have q4146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4143 q4138 q4145
   have q4147 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2671 (⟨0, 319999999999984, 0⟩) (⟨319999999999984, 0, 0⟩) rfl
   have q4148 := @RankCircuits.Cash.Proof.right1 ℝ _ q3794 q3823 q2681 RankCircuits.Cash.Proof.z q3794 q4147 (@RankCircuits.Cash.Proof.azr ℝ q5 q3794)
   have q4149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2832 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4150 := @RankCircuits.Cash.Proof.right1 ℝ _ q3710 q2833 q2864 RankCircuits.Cash.Proof.z q3710 q4149 (@RankCircuits.Cash.Proof.azr ℝ q5 q3710)
   let q4151 := RankCircuits.Cash.Proof.node q3740 q3710
   have q4152 := @RankCircuits.Cash.Proof.right1 ℝ _ q3740 q3730 q2864 q3710 q4151 q4150 (@RankCircuits.Cash.Proof.aj ℝ q5 q3740 q3710)
   have q4153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4152 q4148 (@RankCircuits.Cash.Proof.aj ℝ q5 q4151 q3794)
   have q4154 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨1, 0, 0⟩) (⟨17951999999999, 0, 0⟩) (⟨17952000000000, 0, 0⟩) rfl
   let q4155 := RankCircuits.Cash.Proof.leaf ⟨17952000000000, 0, 0⟩ q231
   have q4156 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4154 (@RankCircuits.Cash.Proof.aj ℝ q5 q3905 q4155)
   let q4157 := RankCircuits.Cash.Proof.node q3905 q4155
   have q4158 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4156 (@RankCircuits.Cash.Proof.aj ℝ q5 q4157 q3968)
   have q4159 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4151 q3794) (RankCircuits.Cash.Proof.node q4157 q3968)
   have q4160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4153 q4158 q4159
   have q4161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4146 q4160 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4126 q4161 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4097 q4162 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q749 (⟨80000, 0, 0⟩) (⟨0, 80000, 0⟩) rfl
   have q4166 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨480453020073390565886329759938879, 0, 24999999⟩) (⟨0, 480453020073390565886329759938879, 24999999⟩) rfl
   have q4167 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q729 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q4168 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨480453020073390565886329759938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q736 (RankCircuits.Cash.Proof.leaf
     ⟨0, 480453020073390565886329759938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3937 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4166 q4167 q134
   have q4169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4168 q4165 q134
   have q4170 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q791 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q4171 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q806 (⟨639999999999968, 0, 0⟩) (⟨0, 639999999999968, 0⟩) rfl
   have q4172 := @RankCircuits.Cash.Proof.both ℝ _ q798 q813 q3000 q3025 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4170 q4171 q134
   have q4173 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨319999999999984, 0, 0⟩) (⟨0, 319999999999984, 0⟩) rfl
   have q4174 := @RankCircuits.Cash.Proof.both ℝ _ q832 q829 q3104 q3819 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4172 q4173 q134
   have q4175 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨959999999999952, 0, 0⟩) (⟨0, 959999999999952, 0⟩) rfl
   have q4176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨2559999999999808, 0, 0⟩) (⟨0, 2559999999999808, 0⟩) rfl
   have q4177 := @RankCircuits.Cash.Proof.both ℝ _ q2546 q907 q4067 q2689 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4175 q4176 q134
   have q4178 := @RankCircuits.Cash.Proof.both ℝ _ q833 q2548 q4069 q4070 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4174 q4177 q134
   have q4179 := @RankCircuits.Cash.Proof.both ℝ _ q1620 q2550 q4018 q4072 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4169 q4178 q134
   have q4180 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1211 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
   have q4181 := @RankCircuits.Cash.Proof.both ℝ _ q1234 q1206 q3148 q3158 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4180 q1189 q134
   have q4182 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1395 (⟨16000000000, 0, 0⟩) (⟨0, 16000000000, 0⟩) rfl
   have q4183 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1417 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q4184 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1467 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q4185 := @RankCircuits.Cash.Proof.both ℝ _ q1457 q1474 q2730 q3159 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4183 q4184 q134
   have q4186 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1543 (⟨655360000, 0, 0⟩) (⟨0, 655360000, 0⟩) rfl
   have q4187 := @RankCircuits.Cash.Proof.both ℝ _ q1493 q1550 q4074 q3515 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4185 q4186 q134
   have q4188 := @RankCircuits.Cash.Proof.both ℝ _ q1411 q2566 q3207 q4076 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4182 q4187 q134
   have q4189 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1234 q1206)
     (RankCircuits.Cash.Proof.node q1411 q2566) q3179 q4078 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4181 q4188 q134
   have q4190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4179 q4189 q134
   have q4191 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1674 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
   have q4192 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1715 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q4193 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1730 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
   have q4194 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q233 (⟨19999999999999, 0, 0⟩) (⟨0, 19999999999999, 0⟩) rfl
   have q4195 := @RankCircuits.Cash.Proof.both ℝ _ q1737 q1749 q2755 q3881 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4193 q4194 q134
   have q4196 := @RankCircuits.Cash.Proof.both ℝ _ q1722 (RankCircuits.Cash.Proof.node q1737 q1749) q3589 q4081 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4192 q4195 q134
   have q4197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4191 q4196 q134
   have q4198 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1853 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have q4199 := @RankCircuits.Cash.Proof.both ℝ _ q1860 q1901 q3542 q3373 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4198 q3372 q134
   have q4200 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1924 (⟨2000000000, 0, 0⟩) (⟨0, 2000000000, 0⟩) rfl
   have q4201 := @RankCircuits.Cash.Proof.both ℝ _ q2496 q1931 q3603 q3425 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4199 q4200 q134
   have q4202 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1991 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have q4203 := @RankCircuits.Cash.Proof.both ℝ _ q2501 q1998 q3606 q3901 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4201 q4202 q134
   have q4204 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4197 q4203 q134
   have q4205 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2100 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q4206 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2171 (⟨2048000000000, 0, 0⟩) (⟨0, 2048000000000, 0⟩) rfl
   have q4207 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2129 (⟨163840000, 0, 0⟩) (⟨0, 163840000, 0⟩) rfl
   have q4208 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2150 (⟨256000000000, 0, 0⟩) (⟨0, 256000000000, 0⟩) rfl
   have q4209 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4207 q4208 q134
   have q4210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4209 q4206 q134
   have q4211 := @RankCircuits.Cash.Proof.both ℝ _ q2121 q2182 q3062 q4087 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4205 q4210 q134
   have q4212 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1104 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
   have q4213 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2357 (⟨79999999999996, 0, 0⟩) (⟨0, 79999999999996, 0⟩) rfl
   have q4214 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2405 (⟨8192000000000, 0, 0⟩) (⟨0, 8192000000000, 0⟩) rfl
   have q4215 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q533 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4216 := @RankCircuits.Cash.Proof.both ℝ _ q2412 q534 q3404 q540 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4214 q4215 q134
   have q4217 := @RankCircuits.Cash.Proof.both ℝ _ q2379 q2424 q3082 q4089 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4213 q4216 q134
   have q4218 := @RankCircuits.Cash.Proof.both ℝ _ q2310 q2518 q3040 q4091 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4212 q4217 q134
   have q4219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4211 q4218 q134
   have q4220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4204 q4219 q134
   have q4221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4190 q4220 q134
   have q4222 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1891 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q4223 := @RankCircuits.Cash.Proof.both ℝ _ q1902 q1191 q2731 q2775 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4222 q1194 q134
   have q4224 := @RankCircuits.Cash.Proof.right0 ℝ _ q4102 q2866 q2607 RankCircuits.Cash.Proof.z q2866 q4223 (@RankCircuits.Cash.Proof.azl ℝ q5 q2866)
   have q4225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q850 (⟨0, 1279999999999904, 0⟩) (⟨1279999999999904, 0, 0⟩) rfl
   have q4226 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1277 (⟨0, 159999999999992, 0⟩) (⟨159999999999992, 0, 0⟩) rfl
   have q4227 := @RankCircuits.Cash.Proof.both ℝ _ q2604 q1288 (RankCircuits.Cash.Proof.leaf ⟨1279999999999904, 0, 0⟩ q850) q2680 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4225 q4226 q134
   have q4228 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4227 q4224 (@RankCircuits.Cash.Proof.azl ℝ q5 q2866)
   have q4229 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1921 (⟨0, 4000000000, 0⟩) (⟨4000000000, 0, 0⟩) rfl
   have q4230 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1464 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q4231 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q819 (⟨0, 639999999999968, 0⟩) (⟨639999999999968, 0, 0⟩) rfl
   have q4232 := @RankCircuits.Cash.Proof.both ℝ _ q1475 q830 q3001 q3028 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4230 q4231 q134
   have q4233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1106 (⟨29696, 0, 0⟩) (⟨0, 29696, 0⟩) rfl
   have q4234 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1741 (⟨0, 39999999999998, 0⟩) (⟨39999999999998, 0, 0⟩) rfl
   have q4235 := @RankCircuits.Cash.Proof.both ℝ _ q2597 q1750 q4116 q3083 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4233 q4234 q134
   have q4236 := @RankCircuits.Cash.Proof.both ℝ _ q1663 q2599 q4111 q4118 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4232 q4235 q134
   have q4237 := @RankCircuits.Cash.Proof.both ℝ _ q1932 q2601 q2979 (RankCircuits.Cash.Proof.node q4111 q4118) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4229 q4236 q134
   have q4238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4228 q4237 (@RankCircuits.Cash.Proof.azr ℝ q5 q2866)
   have q4239 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q635 (⟨0, 32000000000, 0⟩) (⟨32000000000, 0, 0⟩) rfl
   have q4240 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q978 (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
   have q4241 := @RankCircuits.Cash.Proof.both ℝ _ q717 q1169 q3288 q3307 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4239 q4240 q134
   have q4242 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q980 (⟨0, 1344000000, 0⟩) (⟨1344000000, 0, 0⟩) rfl
   have q4243 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2168 (⟨0, 4096000000000, 0⟩) (⟨4096000000000, 0, 0⟩) rfl
   have q4244 := @RankCircuits.Cash.Proof.both ℝ _ q2613 q2179 q4129 q3405 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4242 q4243 q134
   have q4245 := @RankCircuits.Cash.Proof.both ℝ _ q1646 q2615 q3310 q4131 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4241 q4244 q134
   have q4246 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2259 (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) rfl
   have q4247 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1503 (⟨0, 40000, 0⟩) (⟨40000, 0, 0⟩) rfl
   have q4248 := @RankCircuits.Cash.Proof.both ℝ _ q2269 q1514 q3449 q3468 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4246 q4247 q134
   have q4249 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2005 (⟨0, 655360000, 0⟩) (⟨655360000, 0, 0⟩) rfl
   have q4250 := @RankCircuits.Cash.Proof.both ℝ _ q2617 q2016 q3518 q3513 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4248 q4249 q134
   have q4251 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1419 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q4252 := @RankCircuits.Cash.Proof.both ℝ _ q2619 q1459 q3519 q3590 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4250 q4251 q134
   have q4253 := @RankCircuits.Cash.Proof.both ℝ _ q2621 q2622 q4137 q4135 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4245 q4252 q134
   have q4254 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1755 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q4255 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 27725887199998059049266564, 0⟩) (⟨27725887199998059049266564, 0, 0⟩) rfl
   have q4256 := @RankCircuits.Cash.Proof.right1 ℝ _ q605 (RankCircuits.Cash.Proof.leaf ⟨27725887199998059049266564, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998059049266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q605 q4255 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4256 q4254 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4258 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4257 q4253 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4259 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1827 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
   have q4260 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2102 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q4261 := @RankCircuits.Cash.Proof.both ℝ _ q1845 q2119 q3740 q3710 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4259 q4260 q134
   have q4262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2246 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q4263 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2210 (⟨0, 2048000000000, 0⟩) (⟨2048000000000, 0, 0⟩) rfl
   have q4264 := @RankCircuits.Cash.Proof.both ℝ _ q2256 q2219 q3768 q3788 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4262 q4263 q134
   have q4265 := @RankCircuits.Cash.Proof.both ℝ _ q2536 q2471 q4151 q3794 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4261 q4264 q134
   have q4266 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 9999999999999300, 0⟩) (⟨9999999999999300, 0, 0⟩) rfl
   have q4267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q231 (⟨0, 17952000000000, 0⟩) (⟨17952000000000, 0, 0⟩) rfl
   have q4268 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4266 q4267 q134
   have q4269 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1527 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
   have q4270 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1376 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
   have q4271 := @RankCircuits.Cash.Proof.both ℝ _ q1538 q1387 q3935 q3961 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4269 q4270 q134
   have q4272 := @RankCircuits.Cash.Proof.both ℝ _ q2631 q1566 q4157 q3968 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4268 q4271 q134
   have q4273 := @RankCircuits.Cash.Proof.both ℝ _ q2538 q2633 (RankCircuits.Cash.Proof.node q4151 q3794)
     (RankCircuits.Cash.Proof.node q4157 q3968) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4265 q4272 q134
   have q4274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4258 q4273 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4238 q4274 (@RankCircuits.Cash.Proof.aj ℝ q5 q2866 q605)
   have q4276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4221 q4275 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q4279 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2829 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q4280 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q604 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4281 := @RankCircuits.Cash.Proof.both ℝ _ q2866 q605 q2830 q610 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4279 q4280 q134
   have q4282 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2829 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4283 := @RankCircuits.Cash.Proof.both ℝ _ q2830 q610 q2866 q605 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4282 q608 q134
   have q4285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4279 (@RankCircuits.Cash.Proof.azl ℝ q5 q605)
   have q4286 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q2838 (@RankCircuits.Cash.L.topD ℝ q5 q2840)
   have q4291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q31) rfl
   have q4292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q31) rfl
   have q4293 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q548 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4292
   have q4294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4293 q4291
   have q4295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q31) rfl
   have q4296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4294 q4295
   have q4297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 1 q31) rfl
   have q4298 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4296 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4297
   have q4299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 21 21 q31) rfl
   have q4300 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4298 q4299
   have q4301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 42 1 q31) rfl
   have q4302 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4300 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4301
   have q4303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 43 43 q31) rfl
   have q4304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4302 q4303
   have q4305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 86 1 q31) rfl
   have q4306 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4304 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4305
   have q4307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 87 87 q31) rfl
   have q4308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4306 q4307
   have q4309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 174 1 q31) rfl
   have q4310 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4308 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4309
   have q4311 := RankCircuits.Cash.Proof.preB q3 _ _ _ 175 175 q31
   have q4312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4311 rfl
   have q4313 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4310 q4312
   have q4314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 350 1 q31) rfl
   have q4315 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4313 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4314
   have q4316 := RankCircuits.Cash.Proof.preB q3 _ _ _ 351 351 q31
   have q4317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4316 rfl
   have q4318 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4315 q4317
   have q4319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 702 1 q31) rfl
   have q4320 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4318 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4319
   have q4321 := RankCircuits.Cash.Proof.preB q3 _ _ _ 703 703 q31
   have q4322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4321 rfl
   have q4323 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4320 q4322
   have q4324 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1406 1406 q31
   have q4325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4324 rfl
   have q4326 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4323 q4325
   have q4327 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2812 2812 q31
   have q4328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4327 rfl
   have q4329 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4326 q4328
   have q4330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5624 1 q31) rfl
   have q4331 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q4329 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q4330
   have q4332 := RankCircuits.Cash.Proof.preB q3 _ _ _ 5625 5625 q31
   have q4333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4332 rfl
   have q4334 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4331 q4333
   have q4335 := RankCircuits.Cash.Proof.preB q3 _ _ _ 11250 11250 q31
   have q4336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4335 rfl
   have q4337 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4334 q4336
   have q4338 := RankCircuits.Cash.Proof.preB q3 _ _ _ 22500 22500 q31
   have q4339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4338 rfl
   have q4340 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4337 q4339
   have q4341 := RankCircuits.Cash.Proof.preB q3 _ _ _ 45000 45000 q31
   have q4342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4341 rfl
   have q4343 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q4340 q4342
   have q4344 := RankCircuits.Cash.Proof.preL q3 _ _ _ 90000 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
   have q4345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4344 rfl
   have q4346 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4343 q521 q4345
   have q4347 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4348 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q10 * q11) q14 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q586 q4347
   have q4349 := @RankCircuits.Cash.Proof.aj ℝ q5 q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q4350 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4346 q4348 q4349
   have q4351 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q4350 h
   have q4355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16000000000, 0, 0⟩) (⟨16000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q632) rfl
   have q4356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16000000000, 0, 0⟩) (⟨0, 16000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) rfl
   have q4357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16000000000, 0, 0⟩) (⟨0, 16000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q4358 := RankCircuits.Cash.Proof.leaf ⟨0, 16000000000, 0⟩ q635
   let q4359 := RankCircuits.Cash.Proof.leaf ⟨0, 16000000000, 0⟩ q231
   have q4360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4356 q4357 (@RankCircuits.Cash.Proof.aj ℝ q5 q4358 q4359)
   let q4361 := RankCircuits.Cash.Proof.leaf ⟨16000000000, 0, 0⟩ q632
   have q4362 := @RankCircuits.Cash.Proof.aj ℝ q5 q4361 (RankCircuits.Cash.Proof.node q4358 q4359)
   have q4363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4355 q4360 q4362
   have q4364 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨24022651003668807561612835379, 0, 2499⟩) rfl
   have q4365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24022651003668807561612835379, 0, 2499⟩) (⟨24022651003668807561612835379, 0, 2499⟩) q31 rfl
   have q4366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24022651003668807561612835379, 0, 2499⟩) (⟨0, 13862943599998613605640000, 0⟩) q150 rfl
   have q4367 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4365 q4366 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4368 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q624 q4364 q4367
   have q4369 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612835379, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4361
   have q4370 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 13862943599998613605640000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q4358
   let q4371 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 13862943599998613605640000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q4358
   have q4372 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4370 (@RankCircuits.Cash.Proof.aj ℝ q5 q4371 q4359)
   have q4373 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612835379, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4361) (RankCircuits.Cash.Proof.node q4371 q4359)
   have q4374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4369 q4372 q4373
   have q4375 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q4368 (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q4363) q4374
   let q4377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q242) 1 RankCircuits.Cash.Proof.eps
   let q4378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4377
   let q4379 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q4378) q610
   have q4380 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q242
   have q4381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q4382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4381 (@RankCircuits.Cash.Proof.azl ℝ q5 q605)
   have q4383 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q11 q22 q246 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q21 _ q245 q245 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q245)))
   have q4384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q4383 (@Eq.refl Bool true)
   have q4385 := RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 (RankCircuits.Cash.Proof.preB q21 _ _ _ 1 1 q31)
   have q4386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q10 _ _ _ 1 1 q4385) (@Eq.refl Bool true)
   let q4387 := RankCircuits.Cash.Proof.pre q10 2 (RankCircuits.Cash.Proof.pre q11 2 (RankCircuits.Cash.Proof.pre q21 2 RankCircuits.Cash.Proof.eps))
   let q4388 := RankCircuits.Cash.Proof.pre q10 1 (RankCircuits.Cash.Proof.pre q11 1 (RankCircuits.Cash.Proof.pre q21 2 q245))
   have q4389 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4387) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q4388)
   have q4390 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q4386 q4384 q4389
   have q4391 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q11 q246 q22 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ q21 q245 _ q245 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q245)))
   have q4392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q4391 (@Eq.refl Bool true)
   have q4393 := RankCircuits.Cash.Proof.preB q21 _ _ _ 1 1 (RankCircuits.Cash.Proof.preB q244 _ _ _ 1 1 q31)
   have q4394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q4393 rfl
   let q4395 := RankCircuits.Cash.Proof.pre q21 2 (RankCircuits.Cash.Proof.pre q244 2 RankCircuits.Cash.Proof.eps)
   have q4396 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q4388) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q4395)
   have q4397 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q4392 q4394 q4396
   have q4398 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4390 q4397 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4388 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q4399 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨480453020073390564153461784938879, 0, 24999999⟩) rfl
   have q4400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨480453020073390564153461784938879, 0, 24999999⟩) (⟨480453020073390564153461784938879, 0, 24999999⟩) q31 rfl
   have q4401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨480453020073390564153461784938879, 0, 24999999⟩) (⟨0, 27725887199998058949266564, 0⟩) q150 rfl
   have q4402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4400 q4401 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4403 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q624 q4399 q4402
   have q4404 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨480453020073390564153461784938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q720
   have q4405 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q717
   let q4406 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q717
   have q4407 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4405 (@RankCircuits.Cash.Proof.aj ℝ q5 q4406 q718)
   let q4408 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨480453020073390564153461784938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q720
   let q4409 := RankCircuits.Cash.Proof.node q4406 q718
   have q4410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4404 q4407 (@RankCircuits.Cash.Proof.aj ℝ q5 q4408 q4409)
   have q4411 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q4403 (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q722) q4410
   have q4412 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q4411 (RankCircuits.Cash.Proof.heqMul _ _ _ q733 q738) (@RankCircuits.Cash.Proof.left0 ℝ _ q4408 q4409 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q736 q737 q4408 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q4408 q736) (@RankCircuits.Cash.Proof.aj ℝ _ _ q737)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q4409))
   let q4413 := RankCircuits.Cash.Proof.node q4408 q736
   let q4414 := RankCircuits.Cash.Proof.node q4413 q776
   have q4415 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4413 q776) (@RankCircuits.Cash.Proof.aj ℝ q5 q4414 q772)
   let q4416 := RankCircuits.Cash.Proof.node q4414 q772
   have q4417 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4415 (@RankCircuits.Cash.Proof.aj ℝ q5 q737 q757) (@RankCircuits.Cash.Proof.aj ℝ q5 q4416 q780)
   have q4418 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4416 q780) q4409
   have q4419 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4417 q4418
   have q4420 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4412 q774 q4419
   let q4421 := RankCircuits.Cash.Proof.node q4414 q954
   have q4422 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4414 q954) (@RankCircuits.Cash.Proof.ajs ℝ q5 q772 q799) (@RankCircuits.Cash.Proof.aj ℝ q5 q4421 q962)
   let q4423 := RankCircuits.Cash.Proof.node q4421 q962
   have q4424 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4422 (@RankCircuits.Cash.Proof.aj ℝ q5 q4423 q780)
   let q4425 := RankCircuits.Cash.Proof.node q4406 q966
   have q4426 := @RankCircuits.Cash.Proof.left1 ℝ _ q4406 q718 q846 q966 q4425 (@RankCircuits.Cash.Proof.ajs ℝ q5 q718 q846) (@RankCircuits.Cash.Proof.aj ℝ q5 q4406 q966)
   have q4427 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4426 (@RankCircuits.Cash.Proof.aj ℝ q5 q956 q4425)
   have q4428 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4423 q780) (RankCircuits.Cash.Proof.node q956 q4425)
   have q4429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4424 q4427 q4428
   have q4430 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4420 q960 q4429
   have q4431 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨480453020073390564153461784938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps)
   have q4432 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1608 q4431
   have q4433 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨480453020073390564153461784938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q736
   have q4434 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4432 q4433
   let q4435 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨480453020073390564153461784938879, 0, 24999999⟩ RankCircuits.Cash.Proof.eps) q736
   have q4436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4434 q1607 (@RankCircuits.Cash.Proof.aj ℝ q5 q4435 q756)
   have q4437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4436 q1619 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4438 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4437 q1637 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4438 q1644 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4440 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1650
   have q4441 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1649 q4440
   let q4442 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1650
   have q4443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4441 q1657 (@RankCircuits.Cash.Proof.aj ℝ q5 q4442 q1659)
   have q4444 := @RankCircuits.Cash.Proof.aj ℝ q5 q1668 (RankCircuits.Cash.Proof.node q4442 q1659)
   have q4445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1667 q4443 q4444
   have q4446 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4439 q4445 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4447 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4430 q1605 q4446
   let q4448 := RankCircuits.Cash.Proof.node q4435 q756
   have q4449 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2549 (@RankCircuits.Cash.Proof.aj ℝ q5 q4448 q2550)
   let q4450 := RankCircuits.Cash.Proof.node q4448 q2550
   let q4451 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1234 q1206) (RankCircuits.Cash.Proof.node q1411 q2566)
   have q4452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4449 q2573 (@RankCircuits.Cash.Proof.aj ℝ q5 q4450 q4451)
   have q4453 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4450 q4451) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2578 q2506) (RankCircuits.Cash.Proof.node q2591 q2587))
   have q4454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4452 q2594 q4453
   have q4455 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1759
   let q4456 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 27725887199998058949266564, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1759
   have q4457 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4455 q2623 (@RankCircuits.Cash.Proof.aj ℝ q5 q4456 q2625)
   let q4458 := RankCircuits.Cash.Proof.node q4456 q2625
   let q4459 := RankCircuits.Cash.Proof.node q2538 q2633
   have q4460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4457 q2634 (@RankCircuits.Cash.Proof.aj ℝ q5 q4458 q4459)
   have q4461 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2609 q2610) (RankCircuits.Cash.Proof.node q4458 q4459)
   have q4462 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2611 q4460 q4461
   have q4463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4454 q4462 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4464 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q4447 q2544 q4463
   have q4465 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨480453020073390564153461809938879, 0, 24999999⟩) rfl
   have q4466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨480453020073390564153461809938879, 0, 24999999⟩) (⟨0, 480453020073390564153461809938879, 24999999⟩) q31 rfl
   have q4467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨480453020073390564153461809938879, 0, 24999999⟩) (⟨27725887599998058949238562, 0, 0⟩) q150 rfl
   have q4468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4466 q4467 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4469 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3173 q4465 q4468
   let q4470 := RankCircuits.Cash.Proof.node q3158 q3159
   have q4471 := @RankCircuits.Cash.Proof.ajs ℝ q5 q4470 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps)
   have q4472 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q4470) (RankCircuits.Cash.Proof.leaf
     ⟨27725887599998058949238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4473 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4471 q4472
   have q4474 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3155 q3160) q4469 q4473
   have q4475 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3145 q3150) q4474 (@RankCircuits.Cash.Proof.both ℝ _ q3148 q3149 _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q4470 q3148 q3181 _ q3180 (@RankCircuits.Cash.Proof.aj ℝ _ _ q3181)) (@RankCircuits.Cash.Proof.aj ℝ _ q3149 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q4476 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3248
   have q4477 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3247 q4476
   let q4478 := RankCircuits.Cash.Proof.node q3149 (RankCircuits.Cash.Proof.leaf ⟨27725887599998058949238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q4479 := RankCircuits.Cash.Proof.node q4478 q3239
   have q4480 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4478 q3239) (@RankCircuits.Cash.Proof.aj ℝ q5 q4479 q3220)
   let q4481 := RankCircuits.Cash.Proof.node q4479 q3220
   have q4482 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4480 (@RankCircuits.Cash.Proof.aj ℝ q5 q4481 q3235)
   have q4483 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3248) (RankCircuits.Cash.Proof.node q4481 q3235)
   have q4484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4477 q4482 q4483
   have q4485 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4475 q3245 q4484
   have q4486 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨27725887599998058949238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q605
   let q4487 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨27725887599998058949238562, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4488 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4486 (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q4487)
   let q4489 := RankCircuits.Cash.Proof.node q3149 q4487
   have q4490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4488 q3647 (@RankCircuits.Cash.Proof.aj ℝ q5 q4489 q3646)
   let q4491 := RankCircuits.Cash.Proof.node q4489 q3646
   have q4492 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4490 q3656 (@RankCircuits.Cash.Proof.aj ℝ q5 q4491 q3658)
   have q4493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4492 (@RankCircuits.Cash.Proof.aj ℝ q5 q3235 q3289) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3660)
   let q4494 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4491 q3658) q3660
   have q4495 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4493 (@RankCircuits.Cash.Proof.aj ℝ q5 q3626 q4494)
   have q4496 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3467
   let q4497 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3467
   have q4498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4496 q3635 (@RankCircuits.Cash.Proof.aj ℝ q5 q4497 q3637)
   let q4499 := RankCircuits.Cash.Proof.node q4497 q3637
   have q4500 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4498 (@RankCircuits.Cash.Proof.aj ℝ q5 q4499 q3610)
   have q4501 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4499 q3610) (RankCircuits.Cash.Proof.node q3626 q4494)
   have q4502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4500 q4495 q4501
   have q4504 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3937
   let q4505 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 480453020073390564153461809938879, 24999999⟩ RankCircuits.Cash.Proof.eps) q3937
   have q4506 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4504 (@RankCircuits.Cash.Proof.aj ℝ q5 q4505 q3467)
   let q4507 := RankCircuits.Cash.Proof.node q4505 q3467
   have q4508 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4506 (@RankCircuits.Cash.Proof.aj ℝ q5 q4507 q3822)
   have q4509 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4507 q3822) q3637
   have q4510 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4508 q4509
   have q4511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4510 q4028 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4512 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨27725887599998058949238562, 0, 0⟩) (⟨0, 399999999999971998, 0⟩) (⟨27725887199998058949266564, 0, 0⟩) rfl
   have q4513 := @RankCircuits.Cash.Proof.aj ℝ q5 q605 (RankCircuits.Cash.Proof.leaf ⟨27725887199998058949266564, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4514 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4512 q4513
   let q4515 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨27725887199998058949266564, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4516 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4514 (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q4515)
   have q4517 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q3149 q4515) q3646
   have q4518 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4516 q4517
   have q4519 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4518 q4041 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4520 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4519 q4053 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4521 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4061 q4520 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4522 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4511 q4521 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q4524 := RankCircuits.Cash.Proof.node q4507 q4072
   have q4525 := @RankCircuits.Cash.Proof.right1 ℝ _ q4507 q3822 q3117 q4072 q4524 q4071 (@RankCircuits.Cash.Proof.aj ℝ q5 q4507 q4072)
   let q4526 := RankCircuits.Cash.Proof.node q3179 q4078
   have q4527 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4525 q4079 (@RankCircuits.Cash.Proof.aj ℝ q5 q4524 q4526)
   have q4528 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4524 q4526) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4085 q4025) (RankCircuits.Cash.Proof.node q4093 q4094))
   have q4529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4527 q4096 q4528
   have q4530 := @RankCircuits.Cash.Proof.right0 ℝ _ q3149 q4515 q2964 RankCircuits.Cash.Proof.z q4515 q4139 (@RankCircuits.Cash.Proof.azl ℝ q5 q4515)
   have q4531 := @RankCircuits.Cash.Proof.both ℝ _ q2964 q2980 (RankCircuits.Cash.Proof.node q3149 q4515) q3646 q4515 q1758 (RankCircuits.Cash.Proof.node q4515 q1758) q4530 q4142 (@RankCircuits.Cash.Proof.aj ℝ q5 q4515 q1758)
   have q4532 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4515 q1758) q4144
   have q4533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4531 q4138 q4532
   have q4534 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4533 q4160 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4535 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4126 q4534 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4529 q4535 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4538 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q4539 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨480453020073390564153461784938879, 0, 24999999⟩) (⟨0, 480453020073390564153461809938879, 24999999⟩) (⟨0, 1, 0⟩) rfl
   have q4540 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4539 q4167 q4538
   have q4541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4540 q4165 q4538
   have q4542 := @RankCircuits.Cash.Proof.both ℝ _ q4448 q2550 q4507 q4072 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q4541 q4178 q4538
   have q4543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4542 q4189 q4538
   have q4544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4543 q4220 q4538
   have q4545 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 27725887199998058949266564, 0⟩) (⟨27725887199998058949266564, 0, 0⟩) rfl
   have q4546 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4545 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4547 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4546 q4254 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4547 q4253 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4548 q4273 (@RankCircuits.Cash.Proof.azr ℝ q5 q605)
   have q4550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4238 q4549 (@RankCircuits.Cash.Proof.aj ℝ q5 q2866 q605)
   have q4551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4544 q4550 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4554 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4381 q4281 q134
   have q4555 := @RankCircuits.Cash.Proof.left1 ℝ _ q2830 q610 q605 RankCircuits.Cash.Proof.z q2830 q608 (@RankCircuits.Cash.Proof.azr ℝ q5 q2830)
   have q4556 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q2830 q610) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q605 RankCircuits.Cash.Proof.z q2830 q2830 q141 q4555 (@RankCircuits.Cash.Proof.azl ℝ q5 q2830)
   have q4557 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.azl ℝ q5 q4378)
   have q4558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4557 q608 (@RankCircuits.Cash.Proof.azr ℝ q5 q4378)
   have q4559 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q4560 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q241) q247 q242 RankCircuits.Cash.Proof.z q247 q4559 (@RankCircuits.Cash.Proof.azl ℝ q5 q247)
   have q4561 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4387 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4562 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4395 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q4563 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4387) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q4395) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4387) (RankCircuits.Cash.Proof.leaf
     ⟨16, 0, 0⟩ q4395) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4561 q4562 q134
   have q4564 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4387) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q4395))
   let q4568 := RankCircuits.Cash.Proof.node q736 q4378
   have q4569 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q4568
   have q4570 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q736 q4378) q4569
   let q4571 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q4568
   have q4572 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4570 (@RankCircuits.Cash.Proof.aj ℝ q5 q4571 q737)
   have q4573 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4571 q737) q610
   have q4574 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4572 q4573
   have q4576 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨24022651003668807561612835379, 0, 2499⟩) (⟨1, 0, 0⟩) (⟨24022651003668807561612837879, 0, 2499⟩) rfl
   have q4577 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4361
   have q4578 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4576 q4577
   let q4579 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4361
   have q4580 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4578 (@RankCircuits.Cash.Proof.aj ℝ q5 q4579 q4568)
   let q4581 := RankCircuits.Cash.Proof.node q4579 q4568
   have q4582 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4580 (@RankCircuits.Cash.Proof.aj ℝ q5 q4581 q737)
   have q4583 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 13862943599998613605640000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q610
   let q4584 := RankCircuits.Cash.Proof.node q610 (RankCircuits.Cash.Proof.leaf ⟨0, 13862943599998613605640000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q4585 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4583 (@RankCircuits.Cash.Proof.aj ℝ q5 q4584 q4358)
   let q4586 := RankCircuits.Cash.Proof.node q4584 q4358
   have q4587 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4585 (@RankCircuits.Cash.Proof.aj ℝ q5 q4586 q4359)
   let q4588 := RankCircuits.Cash.Proof.node q4586 q4359
   have q4589 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4581 q737) q4588
   have q4590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4582 q4587 q4589
   let q4592 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 22500 RankCircuits.Cash.Proof.eps)
   have q4593 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4592
   let q4594 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 45000 RankCircuits.Cash.Proof.eps)
   have q4595 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4594
   let q4596 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4592) 1 RankCircuits.Cash.Proof.eps
   have q4597 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4596 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q4598 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4596 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q4599 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4594) 1 RankCircuits.Cash.Proof.eps
   let q4600 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4599
   have q4601 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4598 (@RankCircuits.Cash.Proof.azr ℝ q5 q4600)
   have q4602 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4593 q4595 q4339 q4597 q4601
   have q4603 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q4602)
   have q4604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4599) (@Eq.refl Bool true)
   have q4605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4596) (@Eq.refl Bool true)
   let q4606 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q4599
   let q4607 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q4596
   have q4608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4604 q4605 (@RankCircuits.Cash.Proof.aj ℝ q5 q4606 q4607)
   have q4609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256000000000, 0, 0⟩) (⟨256000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q764) rfl
   have q4610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256000000000, 0, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q761) rfl
   let q4611 := RankCircuits.Cash.Proof.leaf ⟨256000000000, 0, 0⟩ q764
   let q4612 := RankCircuits.Cash.Proof.leaf ⟨0, 512000000000, 0⟩ q761
   have q4613 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4609 q4610 (@RankCircuits.Cash.Proof.aj ℝ q5 q4611 q4612)
   let q4614 := RankCircuits.Cash.Proof.node q4606 q4611
   let q4615 := RankCircuits.Cash.Proof.node q4612 q4607
   have q4616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4606 q4611) (@RankCircuits.Cash.Proof.ajs ℝ q5 q4607 q4612) (@RankCircuits.Cash.Proof.aj ℝ q5 q4614 q4615)
   have q4617 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q4603 q4608) (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q4613) q4616
   have q4618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) rfl
   have q4619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q746) rfl
   let q4620 := RankCircuits.Cash.Proof.leaf ⟨40000, 0, 0⟩ q749
   let q4621 := RankCircuits.Cash.Proof.leaf ⟨0, 80000, 0⟩ q746
   have q4622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4618 q4619 (@RankCircuits.Cash.Proof.aj ℝ q5 q4620 q4621)
   let q4623 := RankCircuits.Cash.Proof.node q4620 q4614
   have q4624 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4620 q4614) (@RankCircuits.Cash.Proof.aj ℝ q5 q4623 q4615)
   have q4625 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4623 q4615) q4621
   have q4626 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4624 q4625
   have q4627 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q753 q4622) q4617 q4626
   let q4628 := RankCircuits.Cash.Proof.node q4581 q4623
   have q4629 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4581 q4623) (@RankCircuits.Cash.Proof.aj ℝ q5 q4628 q4615)
   let q4630 := RankCircuits.Cash.Proof.node q4628 q4615
   let q4631 := RankCircuits.Cash.Proof.node q737 q4621
   have q4632 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4629 (@RankCircuits.Cash.Proof.aj ℝ q5 q737 q4621) (@RankCircuits.Cash.Proof.aj ℝ q5 q4630 q4631)
   have q4633 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4630 q4631) q4588
   have q4634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4632 q4633
   let q4637 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 21 RankCircuits.Cash.Proof.eps)
   let q4638 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4637) 1 RankCircuits.Cash.Proof.eps
   let q4639 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4638
   let q4640 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps)
   let q4641 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4640) 1 RankCircuits.Cash.Proof.eps
   let q4642 := RankCircuits.Cash.Proof.node q4639 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4641) q1112)
   have q4643 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4640
   have q4644 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4637
   let q4645 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4641
   have q4646 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4641 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q4647 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4641) q1112 q4645 q1107 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4646 q1110 q134
   have q4648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4647 (@RankCircuits.Cash.Proof.azr ℝ q5 q4639)
   have q4649 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q4643 q1101 q4644 q4297 (@RankCircuits.Cash.Proof.aj ℝ q5 q4645 q1107) q4648
   let q4653 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps)
   let q4655 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
   have q4657 := fun (q4654 : RankCircuits.Cash.L.D q4655 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4292 _ 1 _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.packD _ _ q328) q4654 rfl
   have q4659 := fun (q4652 : RankCircuits.Cash.L.D q4653 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4291 _ _ _ (RankCircuits.Cash.L.refute _ _ q4657) (RankCircuits.Cash.L.refute _ _ q4657) q4652 rfl
   have q4661 := fun (q4651 : RankCircuits.Cash.L.D q4640 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4295 _ _ _ (RankCircuits.Cash.L.refute _ _ q4659) (RankCircuits.Cash.L.refute _ _ q4659) q4651 rfl
   have q4663 := fun (q4650 : RankCircuits.Cash.L.D q4637 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4297 _ 1 _ (RankCircuits.Cash.L.refute _ _ q4661) (RankCircuits.Cash.L.packD _ _ q328) q4650 rfl
   have q4664 := @RankCircuits.Cash.L.weaken ℝ _ q4637 1 3 rfl (RankCircuits.Cash.L.refute _ _ q4663)
   have q4666 := fun (q4636 : RankCircuits.Cash.L.D q4642 3) => RankCircuits.Cash.L.orClash _ _ _ _ q4649 q4664 q4636
   have q4667 := @RankCircuits.Cash.L.unpackD ℝ q5 q4642 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q4666)
   have q4668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4638) (@Eq.refl Bool true)
   have q4669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4641) (@Eq.refl Bool true)
   have q4670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q4671 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q4641
   let q4672 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q1106
   have q4673 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4669 q4670 (@RankCircuits.Cash.Proof.aj ℝ q5 q4671 q4672)
   let q4674 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q4638
   have q4675 := @RankCircuits.Cash.Proof.aj ℝ q5 q4674 (RankCircuits.Cash.Proof.node q4671 q4672)
   have q4676 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4668 q4673 q4675
   let q4677 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 703 RankCircuits.Cash.Proof.eps)
   have q4678 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4677
   let q4679 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1406 RankCircuits.Cash.Proof.eps)
   have q4680 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4679
   let q4681 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4677) 1 RankCircuits.Cash.Proof.eps
   have q4682 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4681 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q4683 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4681 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q4684 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4679) 1 RankCircuits.Cash.Proof.eps
   let q4685 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4684
   have q4686 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4683 (@RankCircuits.Cash.Proof.azr ℝ q5 q4685)
   have q4687 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4678 q4680 q4322 q4682 q4686
   have q4688 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q4687)
   have q4689 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4684) (@Eq.refl Bool true)
   have q4690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4681) (@Eq.refl Bool true)
   let q4691 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q4684
   let q4692 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q4681
   have q4693 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4689 q4690 (@RankCircuits.Cash.Proof.aj ℝ q5 q4691 q4692)
   have q4694 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q4667 q4676) (RankCircuits.Cash.Proof.heqMul _ _ _ q4688 q4693) (@RankCircuits.Cash.Proof.both ℝ _ q4674 _ q4691 q4692 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q4674 q4691) (@RankCircuits.Cash.Proof.left1 ℝ _ q4671 q4672 q4692 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q4672 q4692) (@RankCircuits.Cash.Proof.aj ℝ _ q4671 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q4695 := RankCircuits.Cash.Proof.node q4674 q4691
   let q4696 := RankCircuits.Cash.Proof.node q4628 q4695
   have q4697 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4628 q4695) (@RankCircuits.Cash.Proof.aj ℝ q5 q4696 q4615)
   let q4698 := RankCircuits.Cash.Proof.node q4696 q4615
   have q4699 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4697 (@RankCircuits.Cash.Proof.aj ℝ q5 q4698 q4631)
   let q4700 := RankCircuits.Cash.Proof.node q4671 (RankCircuits.Cash.Proof.node q4692 q4672)
   have q4701 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4698 q4631) (RankCircuits.Cash.Proof.node q4700 q4588)
   have q4702 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4699 (@RankCircuits.Cash.Proof.ajs ℝ q5 q4588 q4700) q4701
   have q4704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319999999999968, 0, 0⟩) (⟨319999999999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q806) rfl
   have q4705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319999999999968, 0, 0⟩) (⟨0, 639999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q803) rfl
   let q4706 := RankCircuits.Cash.Proof.leaf ⟨319999999999968, 0, 0⟩ q806
   let q4707 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999936, 0⟩ q803
   have q4708 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4704 q4705 (@RankCircuits.Cash.Proof.aj ℝ q5 q4706 q4707)
   let q4709 := RankCircuits.Cash.Proof.node q798 q4706
   have q4710 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q798 q4706) (@RankCircuits.Cash.Proof.aj ℝ q5 q4709 q4707)
   have q4711 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4709 q4707) q799
   have q4712 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4710 q4711
   have q4713 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q795 q800) (RankCircuits.Cash.Proof.heqMul _ _ _ q810 q4708) q4712
   let q4714 := RankCircuits.Cash.Proof.leaf ⟨159999999999984, 0, 0⟩ q822
   let q4715 := RankCircuits.Cash.Proof.node q4709 q4714
   have q4716 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4709 q4714) (@RankCircuits.Cash.Proof.aj ℝ q5 q4715 q4707)
   let q4717 := RankCircuits.Cash.Proof.node q4715 q4707
   have q4718 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4716 (@RankCircuits.Cash.Proof.aj ℝ q5 q4717 q799)
   let q4719 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999968, 0⟩ q819
   have q4720 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4717 q799) q4719
   have q4721 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4718 q4720
   have q4722 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159999999999984, 0, 0⟩) (⟨159999999999984, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) rfl
   have q4723 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159999999999984, 0, 0⟩) (⟨0, 319999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q819) rfl
   have q4724 := @RankCircuits.Cash.Proof.mulL ℝ _ q823 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q819) (RankCircuits.Cash.Proof.leaf ⟨159999999999984, 0, 0⟩ RankCircuits.Cash.Proof.eps) q4714 q4719
     (RankCircuits.Cash.Proof.node q4714 q4719) q4722 q4723 (@RankCircuits.Cash.Proof.aj ℝ q5 q4714 q4719)
   have q4725 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q4713 (RankCircuits.Cash.Proof.heqMul _ _ _ q826 q4724) q4721
   have q4726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639999999999936, 0⟩) (⟨0, 639999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   have q4727 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639999999999936, 0⟩) (⟨0, 639999999999936, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q4728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 639999999999936, 0⟩) (⟨639999999999936, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q803) rfl
   let q4729 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999936, 0⟩ q174
   let q4730 := RankCircuits.Cash.Proof.leaf ⟨639999999999936, 0, 0⟩ q803
   have q4731 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4727 q4728 (@RankCircuits.Cash.Proof.aj ℝ q5 q4729 q4730)
   let q4732 := RankCircuits.Cash.Proof.leaf ⟨0, 639999999999936, 0⟩ q850
   have q4733 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4729 q4730) q4732
   have q4734 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4731 q4726 q4733
   have q4735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4999999999999500, 0, 0⟩) (⟨4999999999999500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q4736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4999999999999500, 0, 0⟩) (⟨0, 4999999999999500, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
   let q4737 := RankCircuits.Cash.Proof.leaf ⟨0, 4999999999999500, 0⟩ q152
   have q4738 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4999999999999500, 0, 0⟩ q174) q4737
   have q4739 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4735 q4736 q4738
   have q4740 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨4999999999999500, 0, 0⟩) (⟨0, 639999999999936, 0⟩) (⟨4359999999999564, 0, 0⟩) rfl
   let q4741 := RankCircuits.Cash.Proof.leaf ⟨4359999999999564, 0, 0⟩ q174
   have q4742 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4740 (@RankCircuits.Cash.Proof.aj ℝ q5 q4741 q4730)
   let q4743 := RankCircuits.Cash.Proof.node q4732 q4737
   have q4744 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4741 q4730) q4743
   have q4745 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4742 (@RankCircuits.Cash.Proof.ajs ℝ q5 q4737 q4732) q4744
   have q4746 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q843 q4739) (RankCircuits.Cash.Proof.heqMul _ _ _ q866 q4734) q4745
   have q4747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279999999999872, 0⟩) (⟨0, 1279999999999872, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q885) rfl
   have q4748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279999999999872, 0⟩) (⟨0, 1279999999999872, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q4749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279999999999872, 0⟩) (⟨1279999999999872, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   let q4750 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999872, 0⟩ q174
   let q4751 := RankCircuits.Cash.Proof.leaf ⟨1279999999999872, 0, 0⟩ q884
   have q4752 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4748 q4749 (@RankCircuits.Cash.Proof.aj ℝ q5 q4750 q4751)
   let q4753 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999872, 0⟩ q885
   have q4754 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4750 q4751) q4753
   have q4755 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4752 q4747 q4754
   have q4756 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨4359999999999564, 0, 0⟩) (⟨0, 1279999999999872, 0⟩) (⟨3079999999999692, 0, 0⟩) rfl
   let q4757 := RankCircuits.Cash.Proof.leaf ⟨3079999999999692, 0, 0⟩ q174
   have q4758 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4756 (@RankCircuits.Cash.Proof.aj ℝ q5 q4757 q4730)
   let q4759 := RankCircuits.Cash.Proof.node q4757 q4730
   have q4760 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4758 (@RankCircuits.Cash.Proof.aj ℝ q5 q4759 q4751)
   let q4761 := RankCircuits.Cash.Proof.node q4759 q4751
   have q4762 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4760 (@RankCircuits.Cash.Proof.aj ℝ q5 q4761 q4753)
   have q4763 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4761 q4753) q4743
   have q4764 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4762 q4763
   have q4765 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q4746 (RankCircuits.Cash.Proof.heqMul _ _ _ q902 q4755) q4764
   have q4766 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q885 (⟨0, 1279999999999872, 0⟩) (⟨1279999999999872, 0, 0⟩) rfl
   have q4767 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨3079999999999692, 0, 0⟩) (⟨0, 2559999999999744, 0⟩) (⟨519999999999948, 0, 0⟩) rfl
   let q4768 := RankCircuits.Cash.Proof.leaf ⟨519999999999948, 0, 0⟩ q174
   have q4769 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4767 (@RankCircuits.Cash.Proof.aj ℝ q5 q4768 q4730)
   let q4770 := RankCircuits.Cash.Proof.node q4768 q4730
   have q4771 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4769 (@RankCircuits.Cash.Proof.aj ℝ q5 q4770 q4751)
   let q4772 := RankCircuits.Cash.Proof.node q4770 q4751
   have q4773 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4771 q4766 (@RankCircuits.Cash.Proof.azr ℝ q5 q4772)
   have q4774 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q4761 q4753) q4743 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2559999999999744, 0⟩ q174) (RankCircuits.Cash.Proof.leaf
     ⟨1279999999999872, 0, 0⟩ q885)) q4772 (RankCircuits.Cash.Proof.node q4772 q4743) q4773 (@RankCircuits.Cash.Proof.aj ℝ q5 q4772 q4743)
   have q4775 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559999999999744, 0⟩) (⟨0, 2559999999999744, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q4776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2559999999999744, 0⟩) (⟨1279999999999872, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q885) rfl
   have q4777 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2559999999999744, 0⟩ q174) (RankCircuits.Cash.Proof.leaf ⟨1279999999999872, 0, 0⟩ q885)
   have q4778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4775 q4776 q4777
   have q4779 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q4765 (RankCircuits.Cash.Proof.heqMul _ _ _ q934 q4778) q4774
   have q4780 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q803 (⟨0, 639999999999936, 0⟩) (⟨639999999999936, 0, 0⟩) rfl
   have q4781 := @RankCircuits.Cash.Proof.right1 ℝ _ q4768 q4730 q4707 RankCircuits.Cash.Proof.z q4768 q4780 (@RankCircuits.Cash.Proof.azr ℝ q5 q4768)
   let q4782 := RankCircuits.Cash.Proof.node q4768 q4751
   have q4783 := @RankCircuits.Cash.Proof.right0 ℝ _ q4770 q4751 q4707 q4768 q4782 q4781 (@RankCircuits.Cash.Proof.aj ℝ q5 q4768 q4751)
   have q4784 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4783 (@RankCircuits.Cash.Proof.aj ℝ q5 q4715 q4782)
   let q4785 := RankCircuits.Cash.Proof.node q4715 q4782
   have q4786 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4784 (@RankCircuits.Cash.Proof.aj ℝ q5 q4785 q799)
   let q4787 := RankCircuits.Cash.Proof.node q4732 q4719
   have q4788 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4719 q4732) (@RankCircuits.Cash.Proof.aj ℝ q5 q4787 q4737)
   have q4789 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4785 q799) (RankCircuits.Cash.Proof.node q4787 q4737)
   have q4790 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4786 q4788 q4789
   have q4791 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q4725 q4779 q4790
   let q4792 := RankCircuits.Cash.Proof.node q799 q4612
   have q4793 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4612 q799) (@RankCircuits.Cash.Proof.aj ℝ q5 q4792 q4607)
   let q4794 := RankCircuits.Cash.Proof.node q4696 q4785
   let q4795 := RankCircuits.Cash.Proof.node q4792 q4607
   have q4796 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4696 q4785) q4793 (@RankCircuits.Cash.Proof.aj ℝ q5 q4794 q4795)
   have q4797 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4794 q4795) q4631
   have q4798 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4796 q4797
   let q4799 := RankCircuits.Cash.Proof.node q4692 q4719
   have q4800 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4692 q4719) (@RankCircuits.Cash.Proof.aj ℝ q5 q4799 q4672)
   let q4801 := RankCircuits.Cash.Proof.node q4799 q4672
   have q4802 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4800 (@RankCircuits.Cash.Proof.aj ℝ q5 q4671 q4801)
   let q4803 := RankCircuits.Cash.Proof.node q4671 q4801
   have q4804 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q4802 (@RankCircuits.Cash.Proof.aj ℝ q5 q4732 q4803)
   let q4805 := RankCircuits.Cash.Proof.node q4737 q4359
   have q4806 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4359 q4737) (@RankCircuits.Cash.Proof.aj ℝ q5 q4586 q4805)
   have q4807 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4732 q4803) (RankCircuits.Cash.Proof.node q4586 q4805)
   have q4808 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4804 q4806 q4807
   have q4809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4798 q4808 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q4811 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4684 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q4812 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2812 RankCircuits.Cash.Proof.eps)
   have q4813 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4812
   have q4814 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4684 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q4815 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4812) 1 RankCircuits.Cash.Proof.eps
   let q4816 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4815
   have q4817 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4814 (@RankCircuits.Cash.Proof.azl ℝ q5 q4816)
   have q4818 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4680 q4813 q4325 q4811 q4817
   have q4819 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4815 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q4820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4814 q4819 q134
   have q4821 := RankCircuits.Cash.L.negD _ _ 4 q4820 (RankCircuits.Cash.L.packD _ _ q4818)
   have q4822 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4684) rfl
   have q4823 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4815) rfl
   let q4824 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q4815
   have q4825 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4822 q4823 (@RankCircuits.Cash.Proof.aj ℝ q5 q4685 q4824)
   have q4826 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q4825 q4821
   have q4827 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q4685 q4824) RankCircuits.Cash.Proof.Kind.eq q4826
   have q4828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4684) rfl
   have q4829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4815) rfl
   let q4830 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q4684
   let q4831 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q4815
   have q4832 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4828 q4829 (@RankCircuits.Cash.Proof.aj ℝ q5 q4830 q4831)
   have q4833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q975) rfl
   have q4834 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q978) rfl
   have q4835 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4834 q1688 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1694)
   let q4836 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q975
   let q4837 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q978
   let q4838 := RankCircuits.Cash.Proof.node q4837 q1694
   have q4839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4833 q4835 (@RankCircuits.Cash.Proof.aj ℝ q5 q4836 q4838)
   let q4840 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 43 RankCircuits.Cash.Proof.eps)
   have q4841 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4840
   let q4842 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 86 RankCircuits.Cash.Proof.eps)
   have q4843 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4842
   let q4844 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4840) 1 RankCircuits.Cash.Proof.eps
   have q4845 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4844 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q4846 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4844 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q4847 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4842) 1 RankCircuits.Cash.Proof.eps
   let q4848 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4847
   have q4849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4846 (@RankCircuits.Cash.Proof.azr ℝ q5 q4848)
   have q4850 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4841 q4843 q4303 q4845 q4849
   have q4851 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q4850)
   have q4852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4847) (@Eq.refl Bool true)
   have q4853 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1024, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4844) (@Eq.refl Bool true)
   let q4854 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q4847
   let q4855 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q4844
   have q4856 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4852 q4853 (@RankCircuits.Cash.Proof.aj ℝ q5 q4854 q4855)
   let q4857 := RankCircuits.Cash.Proof.node q1332 q4854
   have q4858 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1332 q4854) (@RankCircuits.Cash.Proof.aj ℝ q5 q4857 q1183)
   let q4859 := RankCircuits.Cash.Proof.node q4857 q1183
   have q4860 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4858 (@RankCircuits.Cash.Proof.aj ℝ q5 q4859 q4855)
   have q4861 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4859 q4855) q1191
   have q4862 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q4860 q4861
   have q4863 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1208 (RankCircuits.Cash.Proof.heqMul _ _ _ q4851 q4856) q4862
   let q4864 := RankCircuits.Cash.Proof.node q4836 q4857
   have q4865 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4836 q4857) (@RankCircuits.Cash.Proof.aj ℝ q5 q4864 q1183)
   let q4866 := RankCircuits.Cash.Proof.node q4864 q1183
   have q4867 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4865 (@RankCircuits.Cash.Proof.aj ℝ q5 q4866 q4855)
   have q4868 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4866 q4855) (RankCircuits.Cash.Proof.node q1191 q4838)
   have q4869 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4867 (@RankCircuits.Cash.Proof.ajs ℝ q5 q4838 q1191) q4868
   have q4870 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1163 q4839) q4863 q4869
   let q4872 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 175 RankCircuits.Cash.Proof.eps)
   let q4873 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4872) 1 RankCircuits.Cash.Proof.eps
   let q4874 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4873
   let q4875 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 174 RankCircuits.Cash.Proof.eps)
   let q4876 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4875) 1 RankCircuits.Cash.Proof.eps
   let q4877 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4874 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4876)) q1112
   have q4878 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4875
   have q4879 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4872
   let q4880 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4876
   have q4881 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4876 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q4882 := @RankCircuits.Cash.Proof.left1 ℝ _ q4874 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4876) q4880 RankCircuits.Cash.Proof.z q4874 q4881 (@RankCircuits.Cash.Proof.azr ℝ q5 q4874)
   have q4883 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4882 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q4874)
   have q4884 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q4878 q1101 q4879 q4309 (@RankCircuits.Cash.Proof.aj ℝ q5 q4880 q1107) q4883
   let q4888 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 87 RankCircuits.Cash.Proof.eps)
   let q4892 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 42 RankCircuits.Cash.Proof.eps)
   have q4894 := fun (q4891 : RankCircuits.Cash.L.D q4892 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4299 _ _ _ (RankCircuits.Cash.L.refute _ _ q4663) (RankCircuits.Cash.L.refute _ _ q4663) q4891 rfl
   have q4896 := fun (q4890 : RankCircuits.Cash.L.D q4840 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4301 _ 1 _ (RankCircuits.Cash.L.refute _ _ q4894) (RankCircuits.Cash.L.packD _ _ q328) q4890 rfl
   have q4898 := fun (q4889 : RankCircuits.Cash.L.D q4842 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4303 _ _ _ (RankCircuits.Cash.L.refute _ _ q4896) (RankCircuits.Cash.L.refute _ _ q4896) q4889 rfl
   have q4900 := fun (q4887 : RankCircuits.Cash.L.D q4888 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4305 _ 1 _ (RankCircuits.Cash.L.refute _ _ q4898) (RankCircuits.Cash.L.packD _ _ q328) q4887 rfl
   have q4902 := fun (q4886 : RankCircuits.Cash.L.D q4875 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4307 _ _ _ (RankCircuits.Cash.L.refute _ _ q4900) (RankCircuits.Cash.L.refute _ _ q4900) q4886 rfl
   have q4904 := fun (q4885 : RankCircuits.Cash.L.D q4872 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4309 _ 1 _ (RankCircuits.Cash.L.refute _ _ q4902) (RankCircuits.Cash.L.packD _ _ q328) q4885 rfl
   have q4905 := @RankCircuits.Cash.L.weaken ℝ _ q4872 1 3 rfl (RankCircuits.Cash.L.refute _ _ q4904)
   have q4907 := fun (q4871 : RankCircuits.Cash.L.D q4877 3) => RankCircuits.Cash.L.orClash _ _ _ _ q4884 q4905 q4871
   have q4908 := @RankCircuits.Cash.L.unpackD ℝ q5 q4877 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q4907)
   have q4909 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q4910 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4873) (@Eq.refl Bool true)
   have q4911 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4876) (@Eq.refl Bool true)
   let q4912 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q4873
   let q4913 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q4876
   have q4914 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4910 q4911 (@RankCircuits.Cash.Proof.aj ℝ q5 q4912 q4913)
   have q4915 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4912 q4913) q3765
   have q4916 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4914 q4909 q4915
   have q4917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000000000, 0, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   have q4918 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512000000000, 0, 0⟩) (⟨512000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q761) rfl
   have q4919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000000000, 0, 0⟩) (⟨0, 512000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1292) rfl
   let q4920 := RankCircuits.Cash.Proof.leaf ⟨512000000000, 0, 0⟩ q761
   let q4921 := RankCircuits.Cash.Proof.leaf ⟨0, 512000000000, 0⟩ q1292
   have q4922 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4918 q4919 (@RankCircuits.Cash.Proof.aj ℝ q5 q4920 q4921)
   have q4923 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4920 q4921) q1371
   have q4924 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4922 q4917 q4923
   have q4925 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q4908 q4916) (RankCircuits.Cash.Proof.heqMul _ _ _ q1303 q4924) (@RankCircuits.Cash.Proof.both ℝ _ _ q3765 _ q1371 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q4912 q4913 q4920 q4921 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q4912 q4920) (@RankCircuits.Cash.Proof.aj ℝ _ q4913 q4921) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ q3765 q1371) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q4926 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39999999999996, 0, 0⟩) (⟨39999999999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1280) rfl
   have q4927 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39999999999996, 0, 0⟩) (⟨0, 79999999999992, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1277) rfl
   let q4928 := RankCircuits.Cash.Proof.leaf ⟨39999999999996, 0, 0⟩ q1280
   let q4929 := RankCircuits.Cash.Proof.leaf ⟨0, 79999999999992, 0⟩ q1277
   have q4930 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4926 q4927 (@RankCircuits.Cash.Proof.aj ℝ q5 q4928 q4929)
   let q4931 := RankCircuits.Cash.Proof.node q4912 q4920
   let q4932 := RankCircuits.Cash.Proof.node q4928 q4931
   let q4933 := RankCircuits.Cash.Proof.node q4913 q4921
   have q4934 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4928 q4931) (@RankCircuits.Cash.Proof.aj ℝ q5 q4932 q4933)
   let q4935 := RankCircuits.Cash.Proof.node q4929 q3765
   have q4936 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4929 q3765) (@RankCircuits.Cash.Proof.aj ℝ q5 q4935 q1371)
   let q4937 := RankCircuits.Cash.Proof.node q4935 q1371
   have q4938 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4932 q4933) q4937
   have q4939 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4934 q4936 q4938
   have q4940 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1284 q4930) q4925 q4939
   let q4941 := RankCircuits.Cash.Proof.node q4921 q1251
   have q4942 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1251 q4921) (@RankCircuits.Cash.Proof.aj ℝ q5 q4913 q4941)
   let q4943 := RankCircuits.Cash.Proof.node q1250 q4932
   let q4944 := RankCircuits.Cash.Proof.node q4913 q4941
   have q4945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1250 q4932) q4942 (@RankCircuits.Cash.Proof.aj ℝ q5 q4943 q4944)
   have q4946 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4943 q4944) q4937
   have q4947 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4945 q4946
   have q4948 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1247 q1252) q4940 q4947
   have q4949 := @RankCircuits.Cash.Proof.right0 ℝ _ q1250 q4932 q1183 RankCircuits.Cash.Proof.z q4932 q1328 (@RankCircuits.Cash.Proof.azl ℝ q5 q4932)
   let q4950 := RankCircuits.Cash.Proof.node q4864 q4932
   have q4951 := @RankCircuits.Cash.Proof.left1 ℝ _ q4864 q1183 q4943 q4932 q4950 q4949 (@RankCircuits.Cash.Proof.aj ℝ q5 q4864 q4932)
   let q4952 := RankCircuits.Cash.Proof.node q4913 q4855
   have q4953 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4855 q4913) (@RankCircuits.Cash.Proof.aj ℝ q5 q4952 q4941)
   let q4954 := RankCircuits.Cash.Proof.node q4952 q4941
   have q4955 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4951 q4953 (@RankCircuits.Cash.Proof.aj ℝ q5 q4950 q4954)
   let q4956 := RankCircuits.Cash.Proof.node q4929 q1191
   have q4957 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1191 q4929) (@RankCircuits.Cash.Proof.aj ℝ q5 q4956 q3765)
   let q4958 := RankCircuits.Cash.Proof.node q4956 q3765
   let q4959 := RankCircuits.Cash.Proof.node q4838 q1371
   have q4960 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4957 (@RankCircuits.Cash.Proof.aj ℝ q5 q4838 q1371) (@RankCircuits.Cash.Proof.aj ℝ q5 q4958 q4959)
   let q4961 := RankCircuits.Cash.Proof.node q4958 q4959
   have q4962 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4950 q4954) q4961
   have q4963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q4955 q4960 q4962
   have q4964 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q4870 q4948 q4963
   let q4965 := RankCircuits.Cash.Proof.node q4831 q4950
   have q4966 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4831 q4950) (@RankCircuits.Cash.Proof.aj ℝ q5 q4830 q4965)
   let q4967 := RankCircuits.Cash.Proof.node q4830 q4965
   have q4968 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4966 (@RankCircuits.Cash.Proof.aj ℝ q5 q4967 q4954)
   have q4969 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4967 q4954) q4961
   have q4970 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q4968 q4969
   have q4971 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q4827 q4832) q4964 q4970
   have q4972 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000000000, 0⟩) (⟨0, 256000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   have q4973 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000000000, 0⟩) (⟨0, 256000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q764) rfl
   have q4974 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256000000000, 0⟩) (⟨256000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1348) rfl
   let q4975 := RankCircuits.Cash.Proof.leaf ⟨0, 256000000000, 0⟩ q764
   let q4976 := RankCircuits.Cash.Proof.leaf ⟨256000000000, 0, 0⟩ q1348
   have q4977 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4973 q4974 (@RankCircuits.Cash.Proof.aj ℝ q5 q4975 q4976)
   let q4978 := RankCircuits.Cash.Proof.leaf ⟨0, 256000000000, 0⟩ q231
   have q4979 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4975 q4976) q4978
   have q4980 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4977 q4972 q4979
   let q4981 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 11250 RankCircuits.Cash.Proof.eps)
   have q4982 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4981
   let q4983 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4981) 1 RankCircuits.Cash.Proof.eps
   have q4984 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4983 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q4985 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4983 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q4986 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4596)
   have q4987 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q4985 q4986
   have q4988 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4982 q4593 q4336 q4984 q4987
   have q4989 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q4988)
   have q4990 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4596) rfl
   have q4991 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4983) (@Eq.refl Bool true)
   let q4992 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q4596
   let q4993 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q4983
   have q4994 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4990 q4991 (@RankCircuits.Cash.Proof.aj ℝ q5 q4992 q4993)
   have q4995 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q4989 q4994) (RankCircuits.Cash.Proof.heqMul _ _ _ q1383 q1388) (@RankCircuits.Cash.Proof.both ℝ _ q4992 q4993 q1386 q1387 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q4992 q1386) (@RankCircuits.Cash.Proof.aj ℝ _ q4993 q1387) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q4996 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000000000, 0⟩) (⟨0, 16000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q632) rfl
   have q4997 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16000000000, 0⟩) (⟨8000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   let q4998 := RankCircuits.Cash.Proof.leaf ⟨0, 16000000000, 0⟩ q632
   let q4999 := RankCircuits.Cash.Proof.leaf ⟨8000000000, 0, 0⟩ q1395
   have q5000 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q4996 q4997 (@RankCircuits.Cash.Proof.aj ℝ q5 q4998 q4999)
   let q5001 := RankCircuits.Cash.Proof.node q4992 q1386
   let q5002 := RankCircuits.Cash.Proof.node q5001 q4999
   have q5003 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5001 q4999) (@RankCircuits.Cash.Proof.aj ℝ q5 q4998 q5002)
   have q5004 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4998 q5002) (RankCircuits.Cash.Proof.node q4993 q1387)
   have q5005 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5003 q5004
   have q5006 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q4995 (RankCircuits.Cash.Proof.heqMul _ _ _ q1407 q5000) q5005
   have q5007 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1364 q4980) q5006 (@RankCircuits.Cash.Proof.both ℝ _ _ q4978 _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q4975 q4976 q4998 q5002 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q4975 q4998) (@RankCircuits.Cash.Proof.aj ℝ _ q4976 q5002) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.right0 ℝ _ q4993 q1387 q4978 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q4978 q4993) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1387)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q5008 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1506) rfl
   have q5009 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1503) rfl
   let q5010 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q1506
   let q5011 := RankCircuits.Cash.Proof.leaf ⟨0, 20000, 0⟩ q1503
   have q5012 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5008 q5009 (@RankCircuits.Cash.Proof.aj ℝ q5 q5010 q5011)
   let q5013 := RankCircuits.Cash.Proof.node q1474 q5010
   have q5014 := @RankCircuits.Cash.Proof.aj ℝ q5 q5013 (RankCircuits.Cash.Proof.node q1475 q5011)
   have q5015 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1474 q5010) (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q5011) q5014
   have q5016 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1471 q1476) (RankCircuits.Cash.Proof.heqMul _ _ _ q1510 q5012) q5015
   have q5017 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327680000, 0, 0⟩) (⟨327680000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1543) rfl
   have q5018 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨327680000, 0, 0⟩) (⟨0, 655360000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   let q5019 := RankCircuits.Cash.Proof.leaf ⟨327680000, 0, 0⟩ q1543
   have q5020 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5017 q5018 (@RankCircuits.Cash.Proof.aj ℝ q5 q5019 q3512)
   let q5021 := RankCircuits.Cash.Proof.node q1537 q5019
   have q5022 := @RankCircuits.Cash.Proof.aj ℝ q5 q5021 (RankCircuits.Cash.Proof.node q3512 q1538)
   have q5023 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1537 q5019) (@RankCircuits.Cash.Proof.ajs ℝ q5 q1538 q3512) q5022
   have q5024 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1534 q1539) (RankCircuits.Cash.Proof.heqMul _ _ _ q1547 q5020) q5023
   let q5025 := RankCircuits.Cash.Proof.node q3512 q5011
   have q5026 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5011 q3512) (@RankCircuits.Cash.Proof.aj ℝ q5 q5025 q1538)
   let q5027 := RankCircuits.Cash.Proof.node q5025 q1538
   have q5028 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5026 (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q5027)
   let q5029 := RankCircuits.Cash.Proof.node q5013 q5021
   have q5030 := @RankCircuits.Cash.Proof.aj ℝ q5 q5029 (RankCircuits.Cash.Proof.node q1475 q5027)
   have q5031 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5013 q5021) q5028 q5030
   have q5032 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5016 q5024 q5031
   let q5033 := RankCircuits.Cash.Proof.node q4993 q4978
   have q5034 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1387 q1538) (@RankCircuits.Cash.Proof.aj ℝ q5 q5033 q1566)
   let q5035 := RankCircuits.Cash.Proof.node q5033 q1566
   have q5036 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5034 (@RankCircuits.Cash.Proof.aj ℝ q5 q5025 q5035)
   let q5037 := RankCircuits.Cash.Proof.node q5025 q5035
   have q5038 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5036 (@RankCircuits.Cash.Proof.aj ℝ q5 q1475 q5037)
   let q5039 := RankCircuits.Cash.Proof.node q4976 q5002
   let q5040 := RankCircuits.Cash.Proof.node q4998 q4975
   let q5041 := RankCircuits.Cash.Proof.node q5039 q5029
   have q5042 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5039 q5029) (@RankCircuits.Cash.Proof.aj ℝ q5 q5040 q5041)
   have q5043 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5040 q5041) (RankCircuits.Cash.Proof.node q1475 q5037)
   have q5044 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5042 q5038 q5043
   have q5045 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5007 q5032 q5044
   have q5046 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 10240000, 0⟩) (⟨0, 655360000, 0⟩) (⟨0, 665600000, 0⟩) rfl
   let q5047 := RankCircuits.Cash.Proof.leaf ⟨0, 665600000, 0⟩ q980
   have q5048 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5046 (@RankCircuits.Cash.Proof.aj ℝ q5 q4837 q5047)
   let q5049 := RankCircuits.Cash.Proof.node q4837 q5047
   have q5050 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5048 (@RankCircuits.Cash.Proof.aj ℝ q5 q5049 q5011)
   have q5051 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 512000000000, 0⟩) (⟨0, 256000000000, 0⟩) (⟨0, 768000000000, 0⟩) rfl
   let q5052 := RankCircuits.Cash.Proof.leaf ⟨0, 768000000000, 0⟩ q231
   have q5053 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5051 (@RankCircuits.Cash.Proof.aj ℝ q5 q4993 q5052)
   let q5054 := RankCircuits.Cash.Proof.node q4993 q5052
   have q5055 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5053 (@RankCircuits.Cash.Proof.aj ℝ q5 q5054 q1566)
   let q5056 := RankCircuits.Cash.Proof.node q5049 q5011
   let q5057 := RankCircuits.Cash.Proof.node q5054 q1566
   have q5058 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5050 q5055 (@RankCircuits.Cash.Proof.aj ℝ q5 q5056 q5057)
   let q5059 := RankCircuits.Cash.Proof.node q1475 q3765
   have q5060 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3765 q1475) (@RankCircuits.Cash.Proof.aj ℝ q5 q4956 q5059)
   let q5061 := RankCircuits.Cash.Proof.node q4956 q5059
   let q5062 := RankCircuits.Cash.Proof.node q5056 q5057
   have q5063 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5060 q5058 (@RankCircuits.Cash.Proof.aj ℝ q5 q5061 q5062)
   let q5064 := RankCircuits.Cash.Proof.node q5040 q4830
   let q5065 := RankCircuits.Cash.Proof.node q4965 q5041
   have q5066 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4830 q5040) (@RankCircuits.Cash.Proof.aj ℝ q5 q4965 q5041) (@RankCircuits.Cash.Proof.aj ℝ q5 q5064 q5065)
   let q5067 := RankCircuits.Cash.Proof.node q5064 q5065
   have q5068 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5066 (@RankCircuits.Cash.Proof.aj ℝ q5 q5067 q4954)
   have q5069 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5067 q4954) (RankCircuits.Cash.Proof.node q5061 q5062)
   have q5070 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5068 q5063 q5069
   have q5071 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q4971 q5045 q5070
   have q5072 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q632 (⟨16000000000, 0, 0⟩) (⟨0, 16000000000, 0⟩) rfl
   have q5073 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps)
   have q5074 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5072 q5073
   have q5075 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4568
   have q5076 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5074 q5075
   have q5077 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q764 (⟨256000000000, 0, 0⟩) (⟨0, 256000000000, 0⟩) rfl
   have q5078 := @RankCircuits.Cash.Proof.left1 ℝ _ q4606 q4611 q4975 RankCircuits.Cash.Proof.z q4606 q5077 (@RankCircuits.Cash.Proof.azr ℝ q5 q4606)
   let q5079 := RankCircuits.Cash.Proof.node q4620 q4606
   have q5080 := @RankCircuits.Cash.Proof.left1 ℝ _ q4620 q4614 q4975 q4606 q5079 q5078 (@RankCircuits.Cash.Proof.aj ℝ q5 q4620 q4606)
   let q5081 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4568
   have q5082 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5076 q5080 (@RankCircuits.Cash.Proof.aj ℝ q5 q5081 q5079)
   have q5083 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4684 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have q5084 := @RankCircuits.Cash.Proof.left1 ℝ _ q4674 q4691 q4830 RankCircuits.Cash.Proof.z q4674 q5083 (@RankCircuits.Cash.Proof.azr ℝ q5 q4674)
   let q5085 := RankCircuits.Cash.Proof.node q5081 q5079
   have q5086 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5082 q5084 (@RankCircuits.Cash.Proof.aj ℝ q5 q5085 q4674)
   let q5087 := RankCircuits.Cash.Proof.node q5085 q4674
   have q5088 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5086 (@RankCircuits.Cash.Proof.aj ℝ q5 q5087 q4785)
   let q5089 := RankCircuits.Cash.Proof.node q1206 q4854
   have q5090 := @RankCircuits.Cash.Proof.right0 ℝ _ q1332 q4854 q799 q1206 q5089 q1629 (@RankCircuits.Cash.Proof.aj ℝ q5 q1206 q4854)
   have q5091 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5090 (@RankCircuits.Cash.Proof.aj ℝ q5 q4836 q5089)
   have q5092 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q761 (⟨0, 512000000000, 0⟩) (⟨512000000000, 0, 0⟩) rfl
   have q5093 := @RankCircuits.Cash.Proof.right1 ℝ _ q4912 q4920 q4612 RankCircuits.Cash.Proof.z q4912 q5092 (@RankCircuits.Cash.Proof.azr ℝ q5 q4912)
   let q5094 := RankCircuits.Cash.Proof.node q4928 q4912
   have q5095 := @RankCircuits.Cash.Proof.right1 ℝ _ q4928 q4931 q4612 q4912 q5094 q5093 (@RankCircuits.Cash.Proof.aj ℝ q5 q4928 q4912)
   let q5096 := RankCircuits.Cash.Proof.node q4836 q5089
   have q5097 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5091 q5095 (@RankCircuits.Cash.Proof.aj ℝ q5 q5096 q5094)
   let q5098 := RankCircuits.Cash.Proof.node q5096 q5094
   have q5099 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5097 (@RankCircuits.Cash.Proof.aj ℝ q5 q4831 q5098)
   have q5100 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4596 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q5101 := @RankCircuits.Cash.Proof.right0 ℝ _ q4992 q1386 q4607 RankCircuits.Cash.Proof.z q1386 q5100 (@RankCircuits.Cash.Proof.azl ℝ q5 q1386)
   let q5102 := RankCircuits.Cash.Proof.node q1386 q4999
   have q5103 := @RankCircuits.Cash.Proof.right0 ℝ _ q5001 q4999 q4607 q1386 q5102 q5101 (@RankCircuits.Cash.Proof.aj ℝ q5 q1386 q4999)
   have q5104 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5103 (@RankCircuits.Cash.Proof.aj ℝ q5 q4976 q5102)
   let q5105 := RankCircuits.Cash.Proof.node q4976 q5102
   have q5106 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5104 (@RankCircuits.Cash.Proof.aj ℝ q5 q5105 q5029)
   have q5107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5099 q5106 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5088 q5107 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5109 := RankCircuits.Cash.Proof.node q4913 q737
   have q5110 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q737 q4913) (@RankCircuits.Cash.Proof.aj ℝ q5 q5109 q4855)
   let q5111 := RankCircuits.Cash.Proof.node q4621 q1251
   have q5112 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4621 q1251) (@RankCircuits.Cash.Proof.aj ℝ q5 q4921 q5111)
   let q5113 := RankCircuits.Cash.Proof.node q5109 q4855
   let q5114 := RankCircuits.Cash.Proof.node q4921 q5111
   have q5115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5110 q5112 (@RankCircuits.Cash.Proof.aj ℝ q5 q5113 q5114)
   have q5116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q5087 q4785) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q4831 q5098) (RankCircuits.Cash.Proof.node q5105 q5029)))
     (RankCircuits.Cash.Proof.node q5113 q5114)
   have q5117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5108 q5115 q5116
   have q5118 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨4096, 0, 0⟩) (⟨512, 0, 0⟩) (⟨4608, 0, 0⟩) rfl
   let q5119 := RankCircuits.Cash.Proof.node q4692 q1475
   have q5120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4692 q1475) (@RankCircuits.Cash.Proof.aj ℝ q5 q5119 q4719)
   let q5121 := RankCircuits.Cash.Proof.node q5119 q4719
   let q5122 := RankCircuits.Cash.Proof.leaf ⟨4608, 0, 0⟩ q1106
   have q5123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5120 q5118 (@RankCircuits.Cash.Proof.aj ℝ q5 q5121 q5122)
   let q5124 := RankCircuits.Cash.Proof.node q5121 q5122
   have q5125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5123 (@RankCircuits.Cash.Proof.aj ℝ q5 q4671 q5124)
   let q5126 := RankCircuits.Cash.Proof.node q4732 q4929
   have q5127 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4732 q4929) (@RankCircuits.Cash.Proof.aj ℝ q5 q5126 q1191)
   let q5128 := RankCircuits.Cash.Proof.node q5126 q1191
   have q5129 := @RankCircuits.Cash.Proof.aj ℝ q5 q5128 (RankCircuits.Cash.Proof.node q4671 q5124)
   have q5130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5127 q5125 q5129
   let q5131 := RankCircuits.Cash.Proof.node q4358 q4837
   have q5132 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4358 q4837) (@RankCircuits.Cash.Proof.aj ℝ q5 q5131 q5047)
   let q5133 := RankCircuits.Cash.Proof.node q5131 q5047
   have q5134 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5132 (@RankCircuits.Cash.Proof.aj ℝ q5 q5133 q5011)
   let q5135 := RankCircuits.Cash.Proof.node q5133 q5011
   have q5136 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5134 (@RankCircuits.Cash.Proof.aj ℝ q5 q4584 q5135)
   have q5137 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 16000000000, 0⟩) (⟨0, 768000000000, 0⟩) (⟨0, 784000000000, 0⟩) rfl
   let q5138 := RankCircuits.Cash.Proof.node q4737 q4993
   let q5139 := RankCircuits.Cash.Proof.leaf ⟨0, 784000000000, 0⟩ q231
   have q5140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4737 q4993) q5137 (@RankCircuits.Cash.Proof.aj ℝ q5 q5138 q5139)
   let q5141 := RankCircuits.Cash.Proof.node q5138 q5139
   have q5142 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5140 (@RankCircuits.Cash.Proof.aj ℝ q5 q5141 q1566)
   have q5143 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q4584 q5135) (RankCircuits.Cash.Proof.node q5141 q1566)
   have q5144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5136 q5142 q5143
   have q5145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5130 q5144 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5117 q5145 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5148 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4888
   let q5149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4888) 1 RankCircuits.Cash.Proof.eps
   have q5150 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q5149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5151 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5152 := @RankCircuits.Cash.Proof.left1 ℝ _ q4880 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q5149) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q5149) RankCircuits.Cash.Proof.z q4880 q5151 (@RankCircuits.Cash.Proof.azr ℝ q5 q4880)
   have q5153 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q5148 q4878 q4307 q5150 q5152
   have q5154 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q5153)
   have q5155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4876) rfl
   have q5156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 512, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5149) (@Eq.refl Bool true)
   let q5157 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q4876
   let q5158 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q5149
   have q5159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5155 q5156 (@RankCircuits.Cash.Proof.aj ℝ q5 q5157 q5158)
   have q5160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q5161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1674) rfl
   have q5162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1676) rfl
   let q5163 := RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q1674
   let q5164 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q1676
   have q5165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5161 q5162 (@RankCircuits.Cash.Proof.aj ℝ q5 q5163 q5164)
   let q5166 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q980
   have q5167 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5163 q5164) q5166
   have q5168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5165 q5160 q5167
   have q5169 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5154 q5159) (RankCircuits.Cash.Proof.heqMul _ _ _ q1687 q5168) (@RankCircuits.Cash.Proof.both ℝ _ q5157 q5158 _ q5166 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q5163 q5164 q5157 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q5157 q5163) (@RankCircuits.Cash.Proof.aj ℝ _ _ q5164)) (@RankCircuits.Cash.Proof.ajs ℝ _ q5158 q5166) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q5170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1730) rfl
   have q5171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1727) rfl
   let q5172 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q1730
   let q5173 := RankCircuits.Cash.Proof.leaf ⟨0, 640000, 0⟩ q1727
   have q5174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5170 q5171 (@RankCircuits.Cash.Proof.aj ℝ q5 q5172 q5173)
   have q5175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999999999999, 0, 0⟩) (⟨9999999999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
   have q5176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9999999999999, 0, 0⟩) (⟨0, 19999999999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1741) rfl
   let q5177 := RankCircuits.Cash.Proof.leaf ⟨9999999999999, 0, 0⟩ q233
   let q5178 := RankCircuits.Cash.Proof.leaf ⟨0, 19999999999998, 0⟩ q1741
   have q5179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5175 q5176 (@RankCircuits.Cash.Proof.aj ℝ q5 q5177 q5178)
   let q5180 := RankCircuits.Cash.Proof.node q5172 q5177
   have q5181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5172 q5177) (@RankCircuits.Cash.Proof.aj ℝ q5 q5180 q5173)
   have q5182 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5180 q5173) q5178
   have q5183 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5181 q5182
   have q5184 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1734 q5174) (RankCircuits.Cash.Proof.heqMul _ _ _ q1746 q5179) q5183
   let q5185 := RankCircuits.Cash.Proof.node q5180 q1786
   have q5186 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5180 q1786) (@RankCircuits.Cash.Proof.aj ℝ q5 q5185 q5173)
   let q5187 := RankCircuits.Cash.Proof.node q5185 q5173
   have q5188 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5186 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q5187)
   let q5189 := RankCircuits.Cash.Proof.node q1788 q5178
   have q5190 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q5187) q5189
   have q5191 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5188 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5178 q1788) q5190
   have q5192 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5184 (RankCircuits.Cash.Proof.heqMul _ _ _ q1781 q1790) q5191
   let q5193 := RankCircuits.Cash.Proof.node q1709 q5185
   let q5194 := RankCircuits.Cash.Proof.node q1710 q5173
   have q5195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1709 q5185) (@RankCircuits.Cash.Proof.aj ℝ q5 q1710 q5173) (@RankCircuits.Cash.Proof.aj ℝ q5 q5193 q5194)
   let q5196 := RankCircuits.Cash.Proof.node q5193 q5194
   have q5197 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5195 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q5196)
   have q5198 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q5196) q5189
   have q5199 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5197 q5198
   have q5200 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1706 q1711) q5192 q5199
   let q5201 := RankCircuits.Cash.Proof.node q5157 q5163
   let q5202 := RankCircuits.Cash.Proof.node q5201 q5193
   have q5203 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5201 q5193) (@RankCircuits.Cash.Proof.aj ℝ q5 q5202 q5164)
   let q5204 := RankCircuits.Cash.Proof.node q5202 q5164
   have q5205 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5203 (@RankCircuits.Cash.Proof.aj ℝ q5 q5204 q5194)
   let q5206 := RankCircuits.Cash.Proof.node q5204 q5194
   have q5207 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5205 (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q5206)
   let q5208 := RankCircuits.Cash.Proof.node q5166 q5158
   have q5209 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1785 q5206) (RankCircuits.Cash.Proof.node q5189 q5208)
   have q5210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5207 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5208 q5189) q5209
   have q5211 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5169 q5200 q5210
   have q5212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1825) rfl
   have q5213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q5214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1827) rfl
   have q5215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5213 q5214 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5216 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q1825
   let q5217 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q980
   let q5218 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q1827
   let q5219 := RankCircuits.Cash.Proof.node q5217 q5218
   have q5220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5212 q5215 (@RankCircuits.Cash.Proof.aj ℝ q5 q5216 q5219)
   have q5221 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1838 q5220) (RankCircuits.Cash.Proof.heqMul _ _ _ q1879 q1884) (@RankCircuits.Cash.Proof.left0 ℝ _ q5216 q5219 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1882 q1883 q5216 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q5216 q1883) (@RankCircuits.Cash.Proof.aj ℝ _ q1882 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q5219))
   have q5222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1924) rfl
   have q5223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1000000000, 0, 0⟩) (⟨0, 2000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1921) rfl
   let q5224 := RankCircuits.Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q1924
   let q5225 := RankCircuits.Cash.Proof.leaf ⟨0, 2000000000, 0⟩ q1921
   have q5226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5222 q5223 (@RankCircuits.Cash.Proof.aj ℝ q5 q5224 q5225)
   let q5227 := RankCircuits.Cash.Proof.node q5216 q1883
   let q5228 := RankCircuits.Cash.Proof.node q5227 q5224
   have q5229 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5227 q5224) (@RankCircuits.Cash.Proof.aj ℝ q5 q1882 q5228)
   have q5230 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1882 q5228) (RankCircuits.Cash.Proof.node q5225 q5219)
   have q5231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5229 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5219 q5225) q5230
   have q5232 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5221 (RankCircuits.Cash.Proof.heqMul _ _ _ q1928 q5226) q5231
   let q5234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4844
   let q5235 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4892) 1 RankCircuits.Cash.Proof.eps
   let q5236 := RankCircuits.Cash.Proof.node q5234 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5235) q1112)
   have q5237 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4892
   let q5238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5235
   have q5239 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q5240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5239 q1110 q134
   have q5241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5240 (@RankCircuits.Cash.Proof.azr ℝ q5 q5234)
   have q5242 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q5237 q1101 q4841 q4301 (@RankCircuits.Cash.Proof.aj ℝ q5 q5238 q1107) q5241
   have q5243 := @RankCircuits.Cash.L.weaken ℝ _ q4840 1 3 rfl (RankCircuits.Cash.L.refute _ _ q4896)
   have q5245 := fun (q5233 : RankCircuits.Cash.L.D q5236 3) => RankCircuits.Cash.L.orClash _ _ _ _ q5242 q5243 q5233
   have q5246 := @RankCircuits.Cash.L.unpackD ℝ q5 q5236 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q5245)
   have q5247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4844) rfl
   have q5248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5235) rfl
   have q5249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q5250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5248 q5249 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5251 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q4844
   let q5252 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q5235
   let q5253 := RankCircuits.Cash.Proof.node q5252 (RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q1106)
   have q5254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5247 q5250 (@RankCircuits.Cash.Proof.aj ℝ q5 q5251 q5253)
   have q5255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163840000, 0, 0⟩) (⟨163840000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2008) rfl
   have q5256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨163840000, 0, 0⟩) (⟨0, 327680000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2005) rfl
   let q5257 := RankCircuits.Cash.Proof.leaf ⟨163840000, 0, 0⟩ q2008
   let q5258 := RankCircuits.Cash.Proof.leaf ⟨0, 327680000, 0⟩ q2005
   have q5259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5255 q5256 (@RankCircuits.Cash.Proof.aj ℝ q5 q5257 q5258)
   let q5260 := RankCircuits.Cash.Proof.node q5251 q5257
   let q5261 := RankCircuits.Cash.Proof.node q5253 q5258
   have q5262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5251 q5257) (@RankCircuits.Cash.Proof.aj ℝ q5 q5253 q5258) (@RankCircuits.Cash.Proof.aj ℝ q5 q5260 q5261)
   have q5263 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5246 q5254) (RankCircuits.Cash.Proof.heqMul _ _ _ q2012 q5259) q5262
   have q5264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q975) rfl
   have q5265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240000, 0⟩) (⟨5120000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1676) rfl
   let q5266 := RankCircuits.Cash.Proof.leaf ⟨0, 10240000, 0⟩ q975
   let q5267 := RankCircuits.Cash.Proof.leaf ⟨5120000, 0, 0⟩ q1676
   have q5268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5264 q5265 (@RankCircuits.Cash.Proof.aj ℝ q5 q5266 q5267)
   let q5269 := RankCircuits.Cash.Proof.node q5267 q5260
   have q5270 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5267 q5260) (@RankCircuits.Cash.Proof.aj ℝ q5 q5266 q5269)
   have q5271 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5266 q5269) q5261
   have q5272 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5270 q5271
   have q5273 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1955 q5268) q5263 q5272
   let q5274 := RankCircuits.Cash.Proof.node q5266 q1882
   let q5275 := RankCircuits.Cash.Proof.node q5228 q5269
   have q5276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1882 q5266) (@RankCircuits.Cash.Proof.aj ℝ q5 q5228 q5269) (@RankCircuits.Cash.Proof.aj ℝ q5 q5274 q5275)
   let q5277 := RankCircuits.Cash.Proof.node q5217 q5258
   have q5278 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5217 q5258) (@RankCircuits.Cash.Proof.aj ℝ q5 q5277 q5218)
   let q5279 := RankCircuits.Cash.Proof.node q5225 q5253
   let q5280 := RankCircuits.Cash.Proof.node q5277 q5218
   have q5281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5225 q5253) q5278 (@RankCircuits.Cash.Proof.aj ℝ q5 q5279 q5280)
   have q5282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5274 q5275) (RankCircuits.Cash.Proof.node q5279 q5280)
   have q5283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5276 q5281 q5282
   have q5284 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5232 q5273 q5283
   have q5285 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1676 (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
   have q5286 := @RankCircuits.Cash.Proof.right0 ℝ _ q5267 q5260 q5164 RankCircuits.Cash.Proof.z q5260 q5285 (@RankCircuits.Cash.Proof.azl ℝ q5 q5260)
   let q5287 := RankCircuits.Cash.Proof.node q5228 q5260
   have q5288 := @RankCircuits.Cash.Proof.right1 ℝ _ q5228 q5269 q5164 q5260 q5287 q5286 (@RankCircuits.Cash.Proof.aj ℝ q5 q5228 q5260)
   have q5289 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5288 (@RankCircuits.Cash.Proof.aj ℝ q5 q5202 q5287)
   let q5290 := RankCircuits.Cash.Proof.node q5202 q5287
   have q5291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5289 (@RankCircuits.Cash.Proof.aj ℝ q5 q5290 q5194)
   have q5292 := @RankCircuits.Cash.Proof.right1 ℝ _ q5266 q1882 q1785 q2059 (RankCircuits.Cash.Proof.node q5266 q2059) (@RankCircuits.Cash.Proof.aj ℝ q5 q1785 q1882) (@RankCircuits.Cash.Proof.aj ℝ q5 q5266 q2059)
   have q5293 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5266 q2059) (RankCircuits.Cash.Proof.node q5290 q5194)
   have q5294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5292 q5291 q5293
   have q5295 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   let q5296 := RankCircuits.Cash.Proof.node q3934 q5178
   have q5297 := @RankCircuits.Cash.Proof.left0 ℝ _ q1788 q5178 (RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q1106) q3934 q5296 q5295 (@RankCircuits.Cash.Proof.aj ℝ q5 q3934 q5178)
   have q5298 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5297 (@RankCircuits.Cash.Proof.aj ℝ q5 q5252 q5296)
   let q5299 := RankCircuits.Cash.Proof.node q5252 q5296
   have q5300 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5298 (@RankCircuits.Cash.Proof.aj ℝ q5 q5225 q5299)
   have q5301 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 5120000, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 6400000, 0⟩) rfl
   let q5302 := RankCircuits.Cash.Proof.leaf ⟨0, 6400000, 0⟩ q980
   have q5303 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5301 (@RankCircuits.Cash.Proof.aj ℝ q5 q5302 q5258)
   let q5304 := RankCircuits.Cash.Proof.node q5302 q5258
   let q5305 := RankCircuits.Cash.Proof.node q5218 q5158
   have q5306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5303 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5158 q5218) (@RankCircuits.Cash.Proof.aj ℝ q5 q5304 q5305)
   have q5307 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5225 q5299) (RankCircuits.Cash.Proof.node q5304 q5305)
   have q5308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5300 q5306 q5307
   have q5309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5294 q5308 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5310 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5211 q5284 q5309
   have q5311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163840000, 0⟩) (⟨0, 163840000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2008) rfl
   have q5312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 163840000, 0⟩) (⟨81920000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   let q5313 := RankCircuits.Cash.Proof.leaf ⟨0, 163840000, 0⟩ q2008
   let q5314 := RankCircuits.Cash.Proof.leaf ⟨81920000, 0, 0⟩ q2129
   have q5315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5311 q5312 (@RankCircuits.Cash.Proof.aj ℝ q5 q5313 q5314)
   have q5316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000000000, 0⟩) (⟨0, 256000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1348) rfl
   have q5317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256000000000, 0⟩) (⟨128000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q5318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5316 q5317 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5319 := RankCircuits.Cash.Proof.leaf ⟨128000000000, 0, 0⟩ q2150
   let q5320 := RankCircuits.Cash.Proof.node q5314 q5319
   have q5321 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5314 q5319) (@RankCircuits.Cash.Proof.aj ℝ q5 q5313 q5320)
   let q5322 := RankCircuits.Cash.Proof.leaf ⟨0, 256000000000, 0⟩ q1348
   have q5323 := @RankCircuits.Cash.Proof.aj ℝ q5 q5322 (RankCircuits.Cash.Proof.node q5313 q5320)
   have q5324 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5321 q5323
   have q5325 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2141 q5315) (RankCircuits.Cash.Proof.heqMul _ _ _ q2161 q5318) q5324
   let q5326 := RankCircuits.Cash.Proof.leaf ⟨1024000000000, 0, 0⟩ q2171
   let q5327 := RankCircuits.Cash.Proof.node q5320 q5326
   have q5328 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5320 q5326) (@RankCircuits.Cash.Proof.aj ℝ q5 q5313 q5327)
   let q5329 := RankCircuits.Cash.Proof.node q5313 q5327
   have q5330 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5328 (@RankCircuits.Cash.Proof.aj ℝ q5 q5322 q5329)
   let q5331 := RankCircuits.Cash.Proof.leaf ⟨0, 2048000000000, 0⟩ q2168
   have q5332 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5322 q5329) q5331
   have q5333 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5330 q5332
   have q5334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨1024000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2171) rfl
   have q5335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024000000000, 0, 0⟩) (⟨0, 2048000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2168) rfl
   have q5336 := @RankCircuits.Cash.Proof.mulL ℝ _ q2172 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2168) (RankCircuits.Cash.Proof.leaf ⟨1024000000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q5326 q5331
     (RankCircuits.Cash.Proof.node q5326 q5331) q5334 q5335 (@RankCircuits.Cash.Proof.aj ℝ q5 q5326 q5331)
   have q5337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5325 (RankCircuits.Cash.Proof.heqMul _ _ _ q2175 q5336) q5333
   have q5338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512000000000, 0, 0⟩) (⟨512000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1292) rfl
   have q5339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512000000000, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2210) rfl
   let q5340 := RankCircuits.Cash.Proof.leaf ⟨512000000000, 0, 0⟩ q1292
   let q5341 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000000000, 0⟩ q2210
   have q5342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5338 q5339 (@RankCircuits.Cash.Proof.aj ℝ q5 q5340 q5341)
   let q5343 := RankCircuits.Cash.Proof.node q2207 q5340
   have q5344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2207 q5340) (@RankCircuits.Cash.Proof.aj ℝ q5 q2206 q5343)
   have q5345 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q2206 q5343) q5341
   have q5346 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5344 q5345
   have q5347 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2203 q2208) (RankCircuits.Cash.Proof.heqMul _ _ _ q2215 q5342) q5346
   let q5348 := RankCircuits.Cash.Proof.node q2206 q5313
   let q5349 := RankCircuits.Cash.Proof.node q5327 q5343
   have q5350 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5313 q2206) (@RankCircuits.Cash.Proof.aj ℝ q5 q5327 q5343) (@RankCircuits.Cash.Proof.aj ℝ q5 q5348 q5349)
   let q5351 := RankCircuits.Cash.Proof.node q5348 q5349
   have q5352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5350 (@RankCircuits.Cash.Proof.aj ℝ q5 q5322 q5351)
   have q5353 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5322 q5351) (RankCircuits.Cash.Proof.node q5331 q5341)
   have q5354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5352 (@RankCircuits.Cash.Proof.aj ℝ q5 q5331 q5341) q5353
   have q5355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5337 q5347 q5354
   let q5356 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q1104
   let q5357 := RankCircuits.Cash.Proof.node q2291 q5356
   have q5358 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2291 q5356) (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q5357)
   let q5359 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q1506
   let q5360 := RankCircuits.Cash.Proof.node q2290 q5357
   have q5361 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5358 (@RankCircuits.Cash.Proof.aj ℝ q5 q5359 q5360)
   have q5362 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5359 q5360) q2293
   have q5363 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5361 q5362
   have q5364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1506) rfl
   have q5365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1104) rfl
   have q5366 := @RankCircuits.Cash.Proof.mulL ℝ _ q1507 q1111 (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ RankCircuits.Cash.Proof.eps) q5359 q5356 (RankCircuits.Cash.Proof.node q5359 q5356) q5364 q5365
     (@RankCircuits.Cash.Proof.aj ℝ q5 q5359 q5356)
   have q5367 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2286 q2295) (RankCircuits.Cash.Proof.heqMul _ _ _ q2306 q5366) q5363
   let q5368 := RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ q746
   let q5369 := RankCircuits.Cash.Proof.node q5368 q5357
   have q5370 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5368 q5357) (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q5369)
   let q5371 := RankCircuits.Cash.Proof.node q2290 q5369
   have q5372 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5370 (@RankCircuits.Cash.Proof.aj ℝ q5 q5359 q5371)
   let q5373 := RankCircuits.Cash.Proof.leaf ⟨0, 160000, 0⟩ q2259
   let q5374 := RankCircuits.Cash.Proof.node q2293 q5373
   have q5375 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5359 q5371) q5374
   have q5376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5372 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5373 q2293) q5375
   have q5377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q746) rfl
   have q5378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2259) rfl
   have q5379 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q746) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2259) (RankCircuits.Cash.Proof.leaf ⟨80000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q5368 q5373
     (RankCircuits.Cash.Proof.node q5368 q5373) q5377 q5378 (@RankCircuits.Cash.Proof.aj ℝ q5 q5368 q5373)
   have q5380 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2265 q5379) q5367 q5376
   let q5381 := RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ q1825
   let q5382 := RankCircuits.Cash.Proof.leaf ⟨640000, 0, 0⟩ q1727
   let q5383 := RankCircuits.Cash.Proof.node q2290 q5381
   let q5384 := RankCircuits.Cash.Proof.node q5369 q5382
   have q5385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q5381) (@RankCircuits.Cash.Proof.aj ℝ q5 q5369 q5382) (@RankCircuits.Cash.Proof.aj ℝ q5 q5383 q5384)
   let q5386 := RankCircuits.Cash.Proof.node q5383 q5384
   have q5387 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5385 (@RankCircuits.Cash.Proof.aj ℝ q5 q5359 q5386)
   have q5388 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5359 q5386) q5374
   have q5389 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5387 q5388
   have q5390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1825) rfl
   have q5391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1727) rfl
   have q5392 := @RankCircuits.Cash.Proof.mulL ℝ _ q1826 q2339 (RankCircuits.Cash.Proof.leaf ⟨0, 1280000, 0⟩ RankCircuits.Cash.Proof.eps) q5381 q5382 (RankCircuits.Cash.Proof.node q5381 q5382) q5390 q5391
     (@RankCircuits.Cash.Proof.aj ℝ q5 q5381 q5382)
   have q5393 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5380 (RankCircuits.Cash.Proof.heqMul _ _ _ q2342 q5392) q5389
   have q5394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 39999999999996, 0⟩) (⟨39999999999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2357) rfl
   have q5395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39999999999996, 0⟩) (⟨0, 39999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   have q5396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39999999999996, 0⟩) (⟨0, 39999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1280) rfl
   let q5397 := RankCircuits.Cash.Proof.leaf ⟨0, 39999999999996, 0⟩ q174
   let q5398 := RankCircuits.Cash.Proof.leaf ⟨0, 39999999999996, 0⟩ q1280
   have q5399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5395 q5396 (@RankCircuits.Cash.Proof.aj ℝ q5 q5397 q5398)
   let q5400 := RankCircuits.Cash.Proof.node q5397 q5398
   let q5401 := RankCircuits.Cash.Proof.leaf ⟨39999999999996, 0, 0⟩ q2357
   have q5402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5399 q5394 (@RankCircuits.Cash.Proof.aj ℝ q5 q5400 q5401)
   have q5403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096000000000, 0, 0⟩) (⟨4096000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2405) rfl
   have q5404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096000000000, 0, 0⟩) (⟨0, 8192000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q5405 := RankCircuits.Cash.Proof.leaf ⟨4096000000000, 0, 0⟩ q2405
   let q5406 := RankCircuits.Cash.Proof.leaf ⟨0, 8192000000000, 0⟩ q231
   have q5407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5403 q5404 (@RankCircuits.Cash.Proof.aj ℝ q5 q5405 q5406)
   let q5408 := RankCircuits.Cash.Proof.node q5401 q5405
   have q5409 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5401 q5405) (@RankCircuits.Cash.Proof.aj ℝ q5 q5400 q5408)
   have q5410 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5400 q5408) q5406
   have q5411 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5409 q5410
   have q5412 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2372 q5402) (RankCircuits.Cash.Proof.heqMul _ _ _ q2409 q5407) q5411
   let q5413 := RankCircuits.Cash.Proof.node q5398 q5359
   have q5414 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5359 q5398) (@RankCircuits.Cash.Proof.aj ℝ q5 q5397 q5413)
   let q5415 := RankCircuits.Cash.Proof.node q5384 q5408
   have q5416 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5384 q5408) (@RankCircuits.Cash.Proof.aj ℝ q5 q5383 q5415)
   let q5417 := RankCircuits.Cash.Proof.node q5397 q5413
   let q5418 := RankCircuits.Cash.Proof.node q5383 q5415
   have q5419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5414 q5416 (@RankCircuits.Cash.Proof.aj ℝ q5 q5417 q5418)
   let q5420 := RankCircuits.Cash.Proof.node q5373 q5406
   have q5421 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5373 q5406) (@RankCircuits.Cash.Proof.aj ℝ q5 q2293 q5420)
   have q5422 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5417 q5418) (RankCircuits.Cash.Proof.node q2293 q5420)
   have q5423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5419 q5421 q5422
   have q5424 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5393 q5412 q5423
   let q5425 := RankCircuits.Cash.Proof.node q5381 q2206
   have q5426 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q2206 q5381) (@RankCircuits.Cash.Proof.aj ℝ q5 q5425 q5313)
   let q5427 := RankCircuits.Cash.Proof.node q5425 q5313
   have q5428 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5426 (@RankCircuits.Cash.Proof.aj ℝ q5 q2290 q5427)
   let q5429 := RankCircuits.Cash.Proof.node q2290 q5427
   let q5430 := RankCircuits.Cash.Proof.node q5349 q5415
   have q5431 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5428 (@RankCircuits.Cash.Proof.aj ℝ q5 q5349 q5415) (@RankCircuits.Cash.Proof.aj ℝ q5 q5429 q5430)
   let q5432 := RankCircuits.Cash.Proof.node q5322 q5359
   have q5433 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5322 q5359) (@RankCircuits.Cash.Proof.aj ℝ q5 q5398 q5432)
   let q5434 := RankCircuits.Cash.Proof.node q5398 q5432
   have q5435 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5433 (@RankCircuits.Cash.Proof.aj ℝ q5 q5397 q5434)
   let q5436 := RankCircuits.Cash.Proof.node q5397 q5434
   let q5437 := RankCircuits.Cash.Proof.node q5429 q5430
   have q5438 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5435 q5431 (@RankCircuits.Cash.Proof.aj ℝ q5 q5436 q5437)
   let q5439 := RankCircuits.Cash.Proof.node q5331 q5373
   let q5440 := RankCircuits.Cash.Proof.node q5341 q5406
   have q5441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5331 q5373) (@RankCircuits.Cash.Proof.aj ℝ q5 q5341 q5406) (@RankCircuits.Cash.Proof.aj ℝ q5 q5439 q5440)
   let q5442 := RankCircuits.Cash.Proof.node q5439 q5440
   have q5443 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5441 (@RankCircuits.Cash.Proof.aj ℝ q5 q2293 q5442)
   have q5444 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5436 q5437) (RankCircuits.Cash.Proof.node q2293 q5442)
   have q5445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5438 q5443 q5444
   have q5446 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5355 q5424 q5445
   let q5447 := RankCircuits.Cash.Proof.node q5322 q1785
   let q5448 := RankCircuits.Cash.Proof.node q5359 q1882
   have q5449 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1785 q5322) (@RankCircuits.Cash.Proof.ajs ℝ q5 q1882 q5359) (@RankCircuits.Cash.Proof.aj ℝ q5 q5447 q5448)
   let q5450 := RankCircuits.Cash.Proof.node q5266 q5398
   let q5451 := RankCircuits.Cash.Proof.node q5447 q5448
   have q5452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5266 q5398) q5449 (@RankCircuits.Cash.Proof.aj ℝ q5 q5450 q5451)
   have q5453 := @RankCircuits.Cash.Proof.aj ℝ q5 q5397 (RankCircuits.Cash.Proof.node q5450 q5451)
   have q5454 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5452 q5453
   have q5455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1825 (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
   have q5456 := @RankCircuits.Cash.Proof.both ℝ _ q5216 q1883 q5381 q2206 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q5455 q2494 q134
   have q5457 := @RankCircuits.Cash.Proof.left0 ℝ _ q5227 q5224 q5425 RankCircuits.Cash.Proof.z q5224 q5456 (@RankCircuits.Cash.Proof.azl ℝ q5 q5224)
   have q5458 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2008 (⟨163840000, 0, 0⟩) (⟨0, 163840000, 0⟩) rfl
   have q5459 := @RankCircuits.Cash.Proof.left1 ℝ _ q5251 q5257 q5313 RankCircuits.Cash.Proof.z q5251 q5458 (@RankCircuits.Cash.Proof.azr ℝ q5 q5251)
   have q5460 := @RankCircuits.Cash.Proof.both ℝ _ q5228 q5260 q5425 q5313 q5224 q5251 (RankCircuits.Cash.Proof.node q5224 q5251) q5457 q5459 (@RankCircuits.Cash.Proof.aj ℝ q5 q5224 q5251)
   have q5461 := @RankCircuits.Cash.Proof.left0 ℝ _ q1709 q5185 q2290 RankCircuits.Cash.Proof.z q5185 q2503 (@RankCircuits.Cash.Proof.azl ℝ q5 q5185)
   have q5462 := @RankCircuits.Cash.Proof.left1 ℝ _ q5201 q5193 q2290 q5185 (RankCircuits.Cash.Proof.node q5201 q5185) q5461 (@RankCircuits.Cash.Proof.aj ℝ q5 q5201 q5185)
   have q5463 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5201 q5185) (RankCircuits.Cash.Proof.node q5224 q5251)
   have q5464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5462 q5460 q5463
   have q5465 := @RankCircuits.Cash.Proof.right0 ℝ _ q2207 q5340 q1710 RankCircuits.Cash.Proof.z q5340 q2509 (@RankCircuits.Cash.Proof.azl ℝ q5 q5340)
   have q5466 := @RankCircuits.Cash.Proof.right1 ℝ _ q5327 q5343 q1710 q5340 (RankCircuits.Cash.Proof.node q5327 q5340) q5465 (@RankCircuits.Cash.Proof.aj ℝ q5 q5327 q5340)
   have q5467 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1727 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
   have q5468 := @RankCircuits.Cash.Proof.right1 ℝ _ q5369 q5382 q5173 RankCircuits.Cash.Proof.z q5369 q5467 (@RankCircuits.Cash.Proof.azr ℝ q5 q5369)
   have q5469 := @RankCircuits.Cash.Proof.right0 ℝ _ q5384 q5408 q5173 q5369 (RankCircuits.Cash.Proof.node q5369 q5408) q5468 (@RankCircuits.Cash.Proof.aj ℝ q5 q5369 q5408)
   have q5470 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5327 q5340) (RankCircuits.Cash.Proof.node q5369 q5408)
   have q5471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5466 q5469 q5470
   have q5472 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5464 q5471 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5473 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5454 q5472 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5474 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 2048, 0⟩) (⟨0, 128, 0⟩) (⟨0, 2176, 0⟩) rfl
   let q5475 := RankCircuits.Cash.Proof.leaf ⟨0, 2176, 0⟩ q1106
   have q5476 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5474 (@RankCircuits.Cash.Proof.aj ℝ q5 q5475 q5178)
   let q5477 := RankCircuits.Cash.Proof.node q5475 q5178
   have q5478 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5476 (@RankCircuits.Cash.Proof.aj ℝ q5 q5252 q5477)
   let q5479 := RankCircuits.Cash.Proof.node q5252 q5477
   have q5480 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5478 (@RankCircuits.Cash.Proof.aj ℝ q5 q5225 q5479)
   let q5481 := RankCircuits.Cash.Proof.node q5302 q5331
   let q5482 := RankCircuits.Cash.Proof.node q5373 q5258
   have q5483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5302 q5331) (@RankCircuits.Cash.Proof.ajs ℝ q5 q5258 q5373) (@RankCircuits.Cash.Proof.aj ℝ q5 q5481 q5482)
   let q5484 := RankCircuits.Cash.Proof.node q5218 q5341
   let q5485 := RankCircuits.Cash.Proof.node q5406 q5158
   have q5486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5218 q5341) (@RankCircuits.Cash.Proof.ajs ℝ q5 q5158 q5406) (@RankCircuits.Cash.Proof.aj ℝ q5 q5484 q5485)
   let q5487 := RankCircuits.Cash.Proof.node q5481 q5482
   let q5488 := RankCircuits.Cash.Proof.node q5484 q5485
   have q5489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5483 q5486 (@RankCircuits.Cash.Proof.aj ℝ q5 q5487 q5488)
   have q5490 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5225 q5479) (RankCircuits.Cash.Proof.node q5487 q5488)
   have q5491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5480 q5489 q5490
   have q5492 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5473 q5491 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5493 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5310 q5446 q5492
   have q5494 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨519999999999948, 0, 0⟩) (⟨0, 39999999999996, 0⟩) (⟨479999999999952, 0, 0⟩) rfl
   let q5495 := RankCircuits.Cash.Proof.leaf ⟨479999999999952, 0, 0⟩ q174
   have q5496 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5494 (@RankCircuits.Cash.Proof.aj ℝ q5 q5495 q4751)
   let q5497 := RankCircuits.Cash.Proof.node q5495 q4751
   have q5498 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5496 (@RankCircuits.Cash.Proof.aj ℝ q5 q4715 q5497)
   have q5499 := @RankCircuits.Cash.Proof.aj ℝ q5 q5087 (RankCircuits.Cash.Proof.node q4715 q5497)
   have q5500 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5498 q5499
   have q5501 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q975 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
   have q5502 := @RankCircuits.Cash.Proof.left0 ℝ _ q4836 q5089 q5266 RankCircuits.Cash.Proof.z q5089 q5501 (@RankCircuits.Cash.Proof.azl ℝ q5 q5089)
   have q5503 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1280 (⟨39999999999996, 0, 0⟩) (⟨0, 39999999999996, 0⟩) rfl
   have q5504 := @RankCircuits.Cash.Proof.left0 ℝ _ q4928 q4912 q5398 RankCircuits.Cash.Proof.z q4912 q5503 (@RankCircuits.Cash.Proof.azl ℝ q5 q4912)
   have q5505 := @RankCircuits.Cash.Proof.both ℝ _ q5096 q5094 q5266 q5398 q5089 q4912 (RankCircuits.Cash.Proof.node q5089 q4912) q5502 q5504 (@RankCircuits.Cash.Proof.aj ℝ q5 q5089 q4912)
   have q5506 := @RankCircuits.Cash.Proof.aj ℝ q5 q4831 (RankCircuits.Cash.Proof.node q5089 q4912)
   have q5507 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5505 q5506
   have q5508 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1348 (⟨256000000000, 0, 0⟩) (⟨0, 256000000000, 0⟩) rfl
   have q5509 := @RankCircuits.Cash.Proof.left0 ℝ _ q1386 q4999 q1785 RankCircuits.Cash.Proof.z q4999 q2569 (@RankCircuits.Cash.Proof.azl ℝ q5 q4999)
   have q5510 := @RankCircuits.Cash.Proof.both ℝ _ q4976 q5102 q5322 q1785 RankCircuits.Cash.Proof.z q4999 q4999 q5508 q5509 (@RankCircuits.Cash.Proof.azl ℝ q5 q4999)
   have q5511 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1506 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q5512 := @RankCircuits.Cash.Proof.left1 ℝ _ q1474 q5010 q5359 RankCircuits.Cash.Proof.z q1474 q5511 (@RankCircuits.Cash.Proof.azr ℝ q5 q1474)
   have q5513 := @RankCircuits.Cash.Proof.left0 ℝ _ q1537 q5019 q1882 RankCircuits.Cash.Proof.z q5019 q2564 (@RankCircuits.Cash.Proof.azl ℝ q5 q5019)
   have q5514 := @RankCircuits.Cash.Proof.both ℝ _ q5013 q5021 q5359 q1882 q1474 q5019 (RankCircuits.Cash.Proof.node q1474 q5019) q5512 q5513 (@RankCircuits.Cash.Proof.aj ℝ q5 q1474 q5019)
   have q5515 := @RankCircuits.Cash.Proof.aj ℝ q5 q4999 (RankCircuits.Cash.Proof.node q1474 q5019)
   have q5516 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5510 q5514 q5515
   have q5517 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5507 q5516 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5518 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5500 q5517 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5519 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4844 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q5520 := @RankCircuits.Cash.Proof.right1 ℝ _ q5224 q5251 q4855 RankCircuits.Cash.Proof.z q5224 q5519 (@RankCircuits.Cash.Proof.azr ℝ q5 q5224)
   have q5521 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4876 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q5522 := @RankCircuits.Cash.Proof.right0 ℝ _ q5157 q5163 q4913 RankCircuits.Cash.Proof.z q5163 q5521 (@RankCircuits.Cash.Proof.azl ℝ q5 q5163)
   have q5523 := @RankCircuits.Cash.Proof.right1 ℝ _ q5180 q1786 q737 RankCircuits.Cash.Proof.z q5180 q2576 (@RankCircuits.Cash.Proof.azr ℝ q5 q5180)
   have q5524 := @RankCircuits.Cash.Proof.both ℝ _ q4913 q737 q5201 q5185 q5163 q5180 (RankCircuits.Cash.Proof.node q5163 q5180) q5522 q5523 (@RankCircuits.Cash.Proof.aj ℝ q5 q5163 q5180)
   have q5525 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5163 q5180) q5224
   have q5526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5524 q5520 q5525
   have q5527 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1292 (⟨0, 512000000000, 0⟩) (⟨512000000000, 0, 0⟩) rfl
   have q5528 := @RankCircuits.Cash.Proof.right1 ℝ _ q5327 q5340 q4921 RankCircuits.Cash.Proof.z q5327 q5527 (@RankCircuits.Cash.Proof.azr ℝ q5 q5327)
   have q5529 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q746 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
   have q5530 := @RankCircuits.Cash.Proof.right0 ℝ _ q2291 q5356 q1251 RankCircuits.Cash.Proof.z q5356 q2584 (@RankCircuits.Cash.Proof.azl ℝ q5 q5356)
   have q5531 := @RankCircuits.Cash.Proof.both ℝ _ q4621 q1251 q5368 q5357 RankCircuits.Cash.Proof.z q5356 q5356 q5529 q5530 (@RankCircuits.Cash.Proof.azl ℝ q5 q5356)
   have q5532 := @RankCircuits.Cash.Proof.right0 ℝ _ q5369 q5408 q5111 q5356 (RankCircuits.Cash.Proof.node q5356 q5408) q5531 (@RankCircuits.Cash.Proof.aj ℝ q5 q5356 q5408)
   have q5533 := @RankCircuits.Cash.Proof.aj ℝ q5 q5327 (RankCircuits.Cash.Proof.node q5356 q5408)
   have q5534 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5528 q5532 q5533
   have q5535 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5526 q5534 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5536 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5518 q5535 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5537 := RankCircuits.Cash.Proof.node q5252 q4692
   have q5538 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q4692 q5252) (@RankCircuits.Cash.Proof.aj ℝ q5 q5537 q1475)
   let q5539 := RankCircuits.Cash.Proof.node q5537 q1475
   have q5540 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5538 (@RankCircuits.Cash.Proof.aj ℝ q5 q5539 q4719)
   have q5541 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨4608, 0, 0⟩) (⟨0, 2176, 0⟩) (⟨2432, 0, 0⟩) rfl
   let q5542 := RankCircuits.Cash.Proof.leaf ⟨2432, 0, 0⟩ q1106
   have q5543 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5541 (@RankCircuits.Cash.Proof.aj ℝ q5 q5542 q5178)
   let q5544 := RankCircuits.Cash.Proof.node q5539 q4719
   let q5545 := RankCircuits.Cash.Proof.node q5542 q5178
   have q5546 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5540 q5543 (@RankCircuits.Cash.Proof.aj ℝ q5 q5544 q5545)
   let q5547 := RankCircuits.Cash.Proof.node q4671 q5225
   let q5548 := RankCircuits.Cash.Proof.node q5544 q5545
   have q5549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q4671 q5225) q5546 (@RankCircuits.Cash.Proof.aj ℝ q5 q5547 q5548)
   have q5550 := @RankCircuits.Cash.Proof.aj ℝ q5 q5128 (RankCircuits.Cash.Proof.node q5547 q5548)
   have q5551 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5549 q5550
   have q5552 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 665600000, 0⟩) (⟨0, 6400000, 0⟩) (⟨0, 672000000, 0⟩) rfl
   let q5553 := RankCircuits.Cash.Proof.leaf ⟨0, 672000000, 0⟩ q980
   have q5554 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5552 (@RankCircuits.Cash.Proof.aj ℝ q5 q5553 q5331)
   let q5555 := RankCircuits.Cash.Proof.node q5553 q5331
   have q5556 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5554 (@RankCircuits.Cash.Proof.aj ℝ q5 q5131 q5555)
   let q5557 := RankCircuits.Cash.Proof.node q5373 q5011
   have q5558 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5011 q5373) (@RankCircuits.Cash.Proof.aj ℝ q5 q5557 q5258)
   let q5559 := RankCircuits.Cash.Proof.node q5131 q5555
   let q5560 := RankCircuits.Cash.Proof.node q5557 q5258
   have q5561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5556 q5558 (@RankCircuits.Cash.Proof.aj ℝ q5 q5559 q5560)
   have q5562 := @RankCircuits.Cash.Proof.aj ℝ q5 q4584 (RankCircuits.Cash.Proof.node q5559 q5560)
   have q5563 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5561 q5562
   have q5564 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 784000000000, 0⟩) (⟨0, 8192000000000, 0⟩) (⟨0, 8976000000000, 0⟩) rfl
   let q5565 := RankCircuits.Cash.Proof.leaf ⟨0, 8976000000000, 0⟩ q231
   have q5566 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5564 (@RankCircuits.Cash.Proof.aj ℝ q5 q5138 q5565)
   let q5567 := RankCircuits.Cash.Proof.node q5138 q5565
   let q5568 := RankCircuits.Cash.Proof.node q5158 q1566
   have q5569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5566 (@RankCircuits.Cash.Proof.ajs ℝ q5 q1566 q5158) (@RankCircuits.Cash.Proof.aj ℝ q5 q5567 q5568)
   have q5570 := @RankCircuits.Cash.Proof.aj ℝ q5 q5484 (RankCircuits.Cash.Proof.node q5567 q5568)
   have q5571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5569 q5570
   have q5572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5563 q5571 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5573 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5551 q5572 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5536 q5573 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5576 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4815 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q5577 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5624 RankCircuits.Cash.Proof.eps)
   have q5578 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5577
   have q5579 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4815 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q5580 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5577) 1 RankCircuits.Cash.Proof.eps
   let q5581 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5580
   have q5582 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5579 (@RankCircuits.Cash.Proof.azl ℝ q5 q5581)
   have q5583 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4813 q5578 q4328 q5576 q5582
   have q5584 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5580 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5585 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5579 q5584 q134
   have q5586 := RankCircuits.Cash.L.negD _ _ 4 q5585 (RankCircuits.Cash.L.packD _ _ q5583)
   have q5587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4815) rfl
   have q5588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5580) rfl
   have q5589 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5587 q5588 (@RankCircuits.Cash.Proof.aj ℝ _ q4816 _)
   have q5590 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q5589 q5586
   have q5591 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q4816 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5580)) RankCircuits.Cash.Proof.Kind.eq q5590
   have q5592 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4815) rfl
   have q5593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5580) rfl
   have q5594 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5592 q5593 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q5595 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2646) rfl
   have q5596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 40960000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2643) rfl
   let q5597 := RankCircuits.Cash.Proof.leaf ⟨20480000, 0, 0⟩ q2646
   let q5598 := RankCircuits.Cash.Proof.leaf ⟨0, 40960000, 0⟩ q2643
   have q5599 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5595 q5596 (@RankCircuits.Cash.Proof.aj ℝ q5 q5597 q5598)
   let q5600 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q5580
   let q5601 := RankCircuits.Cash.Proof.node q5600 q5597
   have q5602 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5600 q5597) (@RankCircuits.Cash.Proof.aj ℝ q5 q5601 q5598)
   let q5603 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q4815
   have q5604 := @RankCircuits.Cash.Proof.aj ℝ q5 q5603 (RankCircuits.Cash.Proof.node q5601 q5598)
   have q5605 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5602 q5604
   have q5606 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5591 q5594) (RankCircuits.Cash.Proof.heqMul _ _ _ q2650 q5599) q5605
   let q5608 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4655) 1 RankCircuits.Cash.Proof.eps
   let q5609 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5608
   let q5610 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q5609 q1112) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2953)
   have q5611 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4655
   have q5612 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q5609)
   have q5613 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2953 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q5614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5612 q5613 (@RankCircuits.Cash.Proof.azr ℝ q5 q5609)
   have q5615 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2951 q1101 q5611 q4292 (@RankCircuits.Cash.Proof.ajs ℝ q5 q3134 q1107) q5614
   have q5616 := @RankCircuits.Cash.L.weaken ℝ _ q4655 1 3 rfl (RankCircuits.Cash.L.refute _ _ q4657)
   have q5618 := fun (q5607 : RankCircuits.Cash.L.D q5610 3) => RankCircuits.Cash.L.orClash _ _ _ _ q5615 q5616 q5607
   have q5619 := @RankCircuits.Cash.L.unpackD ℝ q5 q5610 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q5618)
   have q5620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2953) rfl
   have q5621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5608) (@Eq.refl Bool true)
   have q5622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q5623 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q5608
   let q5624 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q1106
   have q5625 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5621 q5622 (@RankCircuits.Cash.Proof.aj ℝ q5 q5623 q5624)
   have q5626 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5623 q5624) q3149
   have q5627 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5625 q5620 q5626
   have q5628 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4873 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q5629 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 350 RankCircuits.Cash.Proof.eps)
   have q5630 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5629
   have q5631 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4873 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q5632 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5629) 1 RankCircuits.Cash.Proof.eps
   let q5633 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5632
   have q5634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5631 (@RankCircuits.Cash.Proof.azl ℝ q5 q5633)
   have q5635 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4879 q5630 q4312 q5628 q5634
   have q5636 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5632 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5637 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5631 q5636 q134
   have q5638 := RankCircuits.Cash.L.negD _ _ 4 q5637 (RankCircuits.Cash.L.packD _ _ q5635)
   have q5639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4873) rfl
   have q5640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5632) rfl
   let q5641 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5632
   have q5642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5639 q5640 (@RankCircuits.Cash.Proof.aj ℝ q5 q4874 q5641)
   have q5643 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q5642 q5638
   have q5644 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q4874 q5641) RankCircuits.Cash.Proof.Kind.eq q5643
   have q5645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4873) rfl
   have q5646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨512, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5632) rfl
   let q5647 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q4873
   let q5648 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q5632
   have q5649 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5645 q5646 (@RankCircuits.Cash.Proof.aj ℝ q5 q5647 q5648)
   let q5650 := RankCircuits.Cash.Proof.node q5623 q5648
   have q5651 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5623 q5648) (@RankCircuits.Cash.Proof.aj ℝ q5 q5650 q5624)
   let q5652 := RankCircuits.Cash.Proof.node q5650 q5624
   have q5653 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5651 (@RankCircuits.Cash.Proof.aj ℝ q5 q5652 q3149)
   have q5654 := @RankCircuits.Cash.Proof.aj ℝ q5 q5647 (RankCircuits.Cash.Proof.node q5652 q3149)
   have q5655 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5653 q5654
   have q5656 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5619 q5627) (RankCircuits.Cash.Proof.heqMul _ _ _ q5644 q5649) q5655
   let q5657 := RankCircuits.Cash.Proof.leaf ⟨0, 1279999999999872, 0⟩ q884
   let q5658 := RankCircuits.Cash.Proof.leaf ⟨639999999999936, 0, 0⟩ q850
   let q5659 := RankCircuits.Cash.Proof.node q5658 q5650
   have q5660 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5658 q5650) (@RankCircuits.Cash.Proof.aj ℝ q5 q5659 q5624)
   let q5661 := RankCircuits.Cash.Proof.node q5659 q5624
   have q5662 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5660 (@RankCircuits.Cash.Proof.aj ℝ q5 q5661 q3149)
   let q5663 := RankCircuits.Cash.Proof.node q5657 q5647
   have q5664 := @RankCircuits.Cash.Proof.aj ℝ q5 q5663 (RankCircuits.Cash.Proof.node q5661 q3149)
   have q5665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5657 q5647) q5662 q5664
   have q5666 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279999999999872, 0⟩) (⟨0, 1279999999999872, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   have q5667 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1279999999999872, 0⟩) (⟨639999999999936, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q850) rfl
   have q5668 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5666 q5667 (@RankCircuits.Cash.Proof.aj ℝ q5 q5657 q5658)
   have q5669 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2666 q5668) q5656 q5665
   let q5670 := RankCircuits.Cash.Proof.leaf ⟨79999999999992, 0, 0⟩ q1277
   let q5671 := RankCircuits.Cash.Proof.node q5659 q5670
   have q5672 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5659 q5670) (@RankCircuits.Cash.Proof.aj ℝ q5 q5671 q5624)
   let q5673 := RankCircuits.Cash.Proof.leaf ⟨0, 159999999999984, 0⟩ q2671
   let q5674 := RankCircuits.Cash.Proof.node q5671 q5624
   let q5675 := RankCircuits.Cash.Proof.node q3149 q5673
   have q5676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5672 (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q5673) (@RankCircuits.Cash.Proof.aj ℝ q5 q5674 q5675)
   have q5677 := @RankCircuits.Cash.Proof.aj ℝ q5 q5663 (RankCircuits.Cash.Proof.node q5674 q5675)
   have q5678 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5676 q5677
   have q5679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79999999999992, 0, 0⟩) (⟨79999999999992, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1277) rfl
   have q5680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79999999999992, 0, 0⟩) (⟨0, 159999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2671) rfl
   have q5681 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1277) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2671) (RankCircuits.Cash.Proof.leaf ⟨79999999999992, 0, 0⟩ RankCircuits.Cash.Proof.eps) q5670 q5673
     (RankCircuits.Cash.Proof.node q5670 q5673) q5679 q5680 (@RankCircuits.Cash.Proof.aj ℝ q5 q5670 q5673)
   have q5682 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5669 (RankCircuits.Cash.Proof.heqMul _ _ _ q2677 q5681) q5678
   let q5683 := RankCircuits.Cash.Proof.node q5601 q5671
   have q5684 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5601 q5671) (@RankCircuits.Cash.Proof.aj ℝ q5 q5683 q5598)
   let q5685 := RankCircuits.Cash.Proof.node q5683 q5598
   have q5686 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5684 (@RankCircuits.Cash.Proof.aj ℝ q5 q5685 q5624)
   let q5687 := RankCircuits.Cash.Proof.node q5685 q5624
   have q5688 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5686 (@RankCircuits.Cash.Proof.aj ℝ q5 q5687 q5675)
   let q5689 := RankCircuits.Cash.Proof.node q5603 q5647
   have q5690 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5603 q5647) (@RankCircuits.Cash.Proof.aj ℝ q5 q5657 q5689)
   let q5691 := RankCircuits.Cash.Proof.node q5657 q5689
   have q5692 := @RankCircuits.Cash.Proof.aj ℝ q5 q5691 (RankCircuits.Cash.Proof.node q5687 q5675)
   have q5693 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5690 q5688 q5692
   have q5694 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5606 q5682 q5693
   have q5695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1730) rfl
   have q5696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2735) rfl
   have q5697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q5698 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5696 q5697 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5699 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q1730
   let q5700 := RankCircuits.Cash.Proof.leaf ⟨320000, 0, 0⟩ q2735
   let q5701 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q980
   have q5702 := @RankCircuits.Cash.Proof.aj ℝ q5 q5699 (RankCircuits.Cash.Proof.node q5700 q5701)
   have q5703 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5695 q5698 q5702
   have q5704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨0, 81920000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2129) rfl
   have q5705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920000, 0⟩) (⟨40960000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2643) rfl
   let q5706 := RankCircuits.Cash.Proof.leaf ⟨0, 81920000, 0⟩ q2129
   let q5707 := RankCircuits.Cash.Proof.leaf ⟨40960000, 0, 0⟩ q2643
   have q5708 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5704 q5705 (@RankCircuits.Cash.Proof.aj ℝ q5 q5706 q5707)
   let q5709 := RankCircuits.Cash.Proof.node q5707 q5700
   have q5710 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5707 q5700) (@RankCircuits.Cash.Proof.aj ℝ q5 q5709 q5701)
   have q5711 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5699 q5706) (RankCircuits.Cash.Proof.node q5709 q5701)
   have q5712 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5706 q5699) q5710 q5711
   have q5713 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2706 q5708) (RankCircuits.Cash.Proof.heqMul _ _ _ q2750 q5703) q5712
   have q5714 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5713 (RankCircuits.Cash.Proof.heqMul _ _ _ q2771 q2778) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q540 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q5699 q5706 q540 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q5706 q540) (@RankCircuits.Cash.Proof.aj ℝ _ q5699 _)) (@RankCircuits.Cash.Proof.both ℝ _ q5709 q5701 q2775 q2764 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q5709 q2775) (@RankCircuits.Cash.Proof.aj ℝ _ q5701 q2764) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q5715 := RankCircuits.Cash.Proof.leaf ⟨0, 128000000000, 0⟩ q2150
   let q5716 := RankCircuits.Cash.Proof.node q5706 q5715
   have q5717 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5706 q5715) (@RankCircuits.Cash.Proof.aj ℝ q5 q5716 q540)
   let q5718 := RankCircuits.Cash.Proof.node q5716 q540
   have q5719 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5717 (@RankCircuits.Cash.Proof.aj ℝ q5 q5699 q5718)
   let q5720 := RankCircuits.Cash.Proof.node q5709 q2775
   let q5721 := RankCircuits.Cash.Proof.leaf ⟨64000000000, 0, 0⟩ q2873
   let q5722 := RankCircuits.Cash.Proof.node q5720 q5721
   let q5723 := RankCircuits.Cash.Proof.node q5701 q2764
   have q5724 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5720 q5721) (@RankCircuits.Cash.Proof.aj ℝ q5 q5722 q5723)
   let q5725 := RankCircuits.Cash.Proof.node q5699 q5718
   have q5726 := @RankCircuits.Cash.Proof.aj ℝ q5 q5725 (RankCircuits.Cash.Proof.node q5722 q5723)
   have q5727 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5719 q5724 q5726
   have q5728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000000000, 0⟩) (⟨0, 128000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2150) rfl
   have q5729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128000000000, 0⟩) (⟨64000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q5730 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5728 q5729 (@RankCircuits.Cash.Proof.aj ℝ q5 q5715 q5721)
   have q5731 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5714 (RankCircuits.Cash.Proof.heqMul _ _ _ q2884 q5730) q5727
   have q5732 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2643 (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
   have q5733 := @RankCircuits.Cash.Proof.right0 ℝ _ q5707 q5700 q5598 RankCircuits.Cash.Proof.z q5700 q5732 (@RankCircuits.Cash.Proof.azl ℝ q5 q5700)
   let q5734 := RankCircuits.Cash.Proof.node q5700 q2775
   have q5735 := @RankCircuits.Cash.Proof.right0 ℝ _ q5709 q2775 q5598 q5700 q5734 q5733 (@RankCircuits.Cash.Proof.aj ℝ q5 q5700 q2775)
   have q5736 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5735 (@RankCircuits.Cash.Proof.aj ℝ q5 q5734 q5721)
   let q5737 := RankCircuits.Cash.Proof.node q5734 q5721
   have q5738 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5736 (@RankCircuits.Cash.Proof.aj ℝ q5 q5683 q5737)
   let q5739 := RankCircuits.Cash.Proof.node q5683 q5737
   have q5740 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5738 (@RankCircuits.Cash.Proof.aj ℝ q5 q5739 q5624)
   let q5741 := RankCircuits.Cash.Proof.node q3149 q5723
   have q5742 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3149 q5723) (@RankCircuits.Cash.Proof.aj ℝ q5 q5741 q5673)
   let q5743 := RankCircuits.Cash.Proof.node q5739 q5624
   let q5744 := RankCircuits.Cash.Proof.node q5741 q5673
   have q5745 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5740 q5742 (@RankCircuits.Cash.Proof.aj ℝ q5 q5743 q5744)
   have q5746 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5691 q5725) (RankCircuits.Cash.Proof.node q5743 q5744)
   have q5747 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5691 q5725) q5745 q5746
   have q5748 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q5694 q5731 q5747
   have q5749 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q4653
   let q5750 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4653) 1 RankCircuits.Cash.Proof.eps
   have q5751 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q5750 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5752 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5750 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5753 := @RankCircuits.Cash.Proof.left1 ℝ _ q4645 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q5750) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q5750) RankCircuits.Cash.Proof.z q4645 q5752 (@RankCircuits.Cash.Proof.azr ℝ q5 q4645)
   have q5754 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q5749 q4643 q4295 q5751 q5753
   have q5755 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q5754)
   have q5756 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4641) rfl
   have q5757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4096, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5750) (@Eq.refl Bool true)
   let q5758 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q4641
   let q5759 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q5750
   have q5760 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5756 q5757 (@RankCircuits.Cash.Proof.aj ℝ q5 q5758 q5759)
   have q5761 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000000, 0, 0⟩) (⟨2000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1921) rfl
   have q5762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2000000000, 0, 0⟩) (⟨0, 4000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2970) rfl
   let q5763 := RankCircuits.Cash.Proof.leaf ⟨2000000000, 0, 0⟩ q1921
   let q5764 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000000, 0⟩ q2970
   have q5765 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5761 q5762 (@RankCircuits.Cash.Proof.aj ℝ q5 q5763 q5764)
   let q5766 := RankCircuits.Cash.Proof.node q2963 q5763
   let q5767 := RankCircuits.Cash.Proof.node q2964 q5764
   have q5768 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q2963 q5763) (@RankCircuits.Cash.Proof.aj ℝ q5 q2964 q5764) (@RankCircuits.Cash.Proof.aj ℝ q5 q5766 q5767)
   have q5769 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2960 q2965) (RankCircuits.Cash.Proof.heqMul _ _ _ q2976 q5765) q5768
   have q5770 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5755 q5760) q5769 (@RankCircuits.Cash.Proof.both ℝ _ q5758 q5759 q5766 q5767 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q5758 q5766) (@RankCircuits.Cash.Proof.ajs ℝ _ q5759 q5767) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q5771 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4638 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5772 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4638 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q5773 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q4638) q5238 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q4638) RankCircuits.Cash.Proof.z q5238 q5772 (@RankCircuits.Cash.Proof.azl ℝ q5 q5238)
   have q5774 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4644 q5237 q4299 q5771 q5773
   have q5775 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5772 q5775 q134
   have q5777 := RankCircuits.Cash.L.negD _ _ 4 q5776 (RankCircuits.Cash.L.packD _ _ q5774)
   have q5778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4638) rfl
   have q5779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5235) rfl
   let q5780 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5235
   have q5781 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5778 q5779 (@RankCircuits.Cash.Proof.aj ℝ q5 q4639 q5780)
   have q5782 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q5781 q5777
   have q5783 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q4639 q5780) RankCircuits.Cash.Proof.Kind.eq q5782
   have q5784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4638) rfl
   have q5785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5235) rfl
   let q5786 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q4638
   let q5787 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 0⟩ q5235
   have q5788 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5784 q5785 (@RankCircuits.Cash.Proof.aj ℝ q5 q5786 q5787)
   let q5790 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4681
   let q5791 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 702 RankCircuits.Cash.Proof.eps)
   let q5792 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5791) 1 RankCircuits.Cash.Proof.eps
   let q5793 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q5790 q1112) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5792)
   have q5794 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5791
   let q5795 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5792
   have q5796 := @RankCircuits.Cash.Proof.left1 ℝ _ q5790 q1112 q1107 RankCircuits.Cash.Proof.z q5790 q1110 (@RankCircuits.Cash.Proof.azr ℝ q5 q5790)
   have q5797 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5792 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q5798 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q5790 q1112) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5792) q1107 q5795 q5790 RankCircuits.Cash.Proof.z q5790 q5796 q5797
     (@RankCircuits.Cash.Proof.azr ℝ q5 q5790)
   have q5799 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q5794 q1101 q4678 q4319 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5795 q1107) q5798
   let q5803 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 351 RankCircuits.Cash.Proof.eps)
   have q5806 := fun (q5804 : RankCircuits.Cash.L.D q5629 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4312 _ _ _ (RankCircuits.Cash.L.refute _ _ q4904) (RankCircuits.Cash.L.refute _ _ q4904) q5804 rfl
   have q5808 := fun (q5802 : RankCircuits.Cash.L.D q5803 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4314 _ 1 _ (RankCircuits.Cash.L.refute _ _ q5806) (RankCircuits.Cash.L.packD _ _ q328) q5802 rfl
   have q5810 := fun (q5801 : RankCircuits.Cash.L.D q5791 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4317 _ _ _ (RankCircuits.Cash.L.refute _ _ q5808) (RankCircuits.Cash.L.refute _ _ q5808) q5801 rfl
   have q5812 := fun (q5800 : RankCircuits.Cash.L.D q4677 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4319 _ 1 _ (RankCircuits.Cash.L.refute _ _ q5810) (RankCircuits.Cash.L.packD _ _ q328) q5800 rfl
   have q5813 := @RankCircuits.Cash.L.weaken ℝ _ q4677 1 3 rfl (RankCircuits.Cash.L.refute _ _ q5812)
   have q5815 := fun (q5789 : RankCircuits.Cash.L.D q5793 3) => RankCircuits.Cash.L.orClash _ _ _ _ q5799 q5813 q5789
   have q5816 := @RankCircuits.Cash.L.unpackD ℝ q5 q5793 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q5815)
   have q5817 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5792) rfl
   have q5818 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4681) rfl
   have q5819 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   let q5820 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q4681
   have q5821 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5818 q5819 (@RankCircuits.Cash.Proof.aj ℝ q5 q5820 q1982)
   let q5822 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q5792
   have q5823 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5820 q1982) q5822
   have q5824 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5821 q5817 q5823
   let q5825 := RankCircuits.Cash.Proof.node q5787 q5820
   have q5826 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5787 q5820) (@RankCircuits.Cash.Proof.aj ℝ q5 q5825 q1982)
   let q5827 := RankCircuits.Cash.Proof.node q5825 q1982
   have q5828 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5826 (@RankCircuits.Cash.Proof.aj ℝ q5 q5827 q5822)
   have q5829 := @RankCircuits.Cash.Proof.aj ℝ q5 q5786 (RankCircuits.Cash.Proof.node q5827 q5822)
   have q5830 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5828 q5829
   have q5831 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q5783 q5788) (RankCircuits.Cash.Proof.heqMul _ _ _ q5816 q5824) q5830
   let q5832 := RankCircuits.Cash.Proof.node q5825 q3001
   have q5833 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5825 q3001) (@RankCircuits.Cash.Proof.aj ℝ q5 q5832 q1982)
   let q5834 := RankCircuits.Cash.Proof.node q5832 q1982
   have q5835 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5833 (@RankCircuits.Cash.Proof.aj ℝ q5 q5834 q5822)
   have q5836 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5786 q3000) (RankCircuits.Cash.Proof.node q5834 q5822)
   have q5837 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5786 q3000) q5835 q5836
   have q5838 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q5831 (RankCircuits.Cash.Proof.heqMul _ _ _ q2997 q3002) q5837
   let q5840 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q5841 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 90000 RankCircuits.Cash.Proof.eps)
   let q5842 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5841) 1 RankCircuits.Cash.Proof.eps
   let q5843 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5842
   let q5844 := RankCircuits.Cash.Proof.node q534 (RankCircuits.Cash.Proof.node q5840 q5843)
   have q5845 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5841
   have q5846 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5842 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q5847 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5842
   have q5848 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q5847 q5843 RankCircuits.Cash.Proof.z q9 q5846 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
   have q5849 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q5848 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
   have q5850 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q5845 q371 q18 q4345 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5843 q534) q5849
   let q5857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5625 RankCircuits.Cash.Proof.eps)
   have q5862 := fun (q5860 : RankCircuits.Cash.L.D q4679 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4322 _ _ _ (RankCircuits.Cash.L.refute _ _ q5812) (RankCircuits.Cash.L.refute _ _ q5812) q5860 rfl
   have q5864 := fun (q5859 : RankCircuits.Cash.L.D q4812 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4325 _ _ _ (RankCircuits.Cash.L.refute _ _ q5862) (RankCircuits.Cash.L.refute _ _ q5862) q5859 rfl
   have q5866 := fun (q5858 : RankCircuits.Cash.L.D q5577 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4328 _ _ _ (RankCircuits.Cash.L.refute _ _ q5864) (RankCircuits.Cash.L.refute _ _ q5864) q5858 rfl
   have q5868 := fun (q5856 : RankCircuits.Cash.L.D q5857 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4330 _ 1 _ (RankCircuits.Cash.L.refute _ _ q5866) (RankCircuits.Cash.L.packD _ _ q328) q5856 rfl
   have q5870 := fun (q5855 : RankCircuits.Cash.L.D q4981 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4333 _ _ _ (RankCircuits.Cash.L.refute _ _ q5868) (RankCircuits.Cash.L.refute _ _ q5868) q5855 rfl
   have q5872 := fun (q5854 : RankCircuits.Cash.L.D q4592 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4336 _ _ _ (RankCircuits.Cash.L.refute _ _ q5870) (RankCircuits.Cash.L.refute _ _ q5870) q5854 rfl
   have q5874 := fun (q5853 : RankCircuits.Cash.L.D q4594 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4339 _ _ _ (RankCircuits.Cash.L.refute _ _ q5872) (RankCircuits.Cash.L.refute _ _ q5872) q5853 rfl
   have q5876 := fun (q5852 : RankCircuits.Cash.L.D q5841 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4342 _ _ _ (RankCircuits.Cash.L.refute _ _ q5874) (RankCircuits.Cash.L.refute _ _ q5874) q5852 rfl
   have q5878 := fun (q5851 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q4345 _ _ _ (RankCircuits.Cash.L.refute _ _ q5876) (RankCircuits.Cash.L.refute _ _ q544) q5851 rfl
   have q5879 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q5878)
   have q5880 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q5881 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5842 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5882 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5880 q5881 q134
   have q5883 := @RankCircuits.Cash.Proof.both ℝ _ q534 (RankCircuits.Cash.Proof.node q5840 q5843) q540 (RankCircuits.Cash.Proof.node q9 q5847) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4215 q5882 q134
   have q5885 := fun (q5839 : RankCircuits.Cash.L.D q5844 3) => RankCircuits.Cash.L.orClash _ _ _ _ q5850 q5879 (RankCircuits.Cash.L.negD _ _ _ q5883 q5839)
   have q5886 := @RankCircuits.Cash.L.unpackD ℝ q5 q5844 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q5885)
   have q5887 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 319999999999968, 0⟩) (⟨319999999999968, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q819) rfl
   have q5888 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319999999999968, 0⟩) (⟨0, 319999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q806) rfl
   have q5889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319999999999968, 0⟩) (⟨0, 319999999999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   let q5890 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999968, 0⟩ q806
   let q5891 := RankCircuits.Cash.Proof.leaf ⟨0, 319999999999968, 0⟩ q174
   have q5892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5888 q5889 (@RankCircuits.Cash.Proof.aj ℝ q5 q5890 q5891)
   let q5893 := RankCircuits.Cash.Proof.leaf ⟨319999999999968, 0, 0⟩ q819
   have q5894 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5890 q5891) q5893
   have q5895 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5892 q5887 q5894
   let q5898 := RankCircuits.Cash.Proof.node q3000 q5890
   have q5899 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3000 q5890) (@RankCircuits.Cash.Proof.aj ℝ q5 q5898 q5891)
   let q5900 := RankCircuits.Cash.Proof.node q5898 q5891
   have q5901 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5899 (@RankCircuits.Cash.Proof.aj ℝ q5 q5786 q5900)
   let q5902 := RankCircuits.Cash.Proof.node q5786 q5900
   have q5903 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5901 (@RankCircuits.Cash.Proof.aj ℝ q5 q5902 q534)
   let q5904 := RankCircuits.Cash.Proof.node q5840 (RankCircuits.Cash.Proof.node q578 q5893)
   let q5905 := RankCircuits.Cash.Proof.node q5832 q5904
   have q5906 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5832 q5904) (@RankCircuits.Cash.Proof.aj ℝ q5 q5905 q1982)
   let q5907 := RankCircuits.Cash.Proof.node q5822 q580
   have q5908 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5822 q580) (@RankCircuits.Cash.Proof.aj ℝ q5 q5843 q5907)
   let q5909 := RankCircuits.Cash.Proof.node q5905 q1982
   let q5910 := RankCircuits.Cash.Proof.node q5843 q5907
   have q5911 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5906 q5908 (@RankCircuits.Cash.Proof.aj ℝ q5 q5909 q5910)
   have q5912 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5902 q534) (RankCircuits.Cash.Proof.node q5909 q5910)
   have q5913 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5903 q5911 q5912
   let q5916 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5803) 1 RankCircuits.Cash.Proof.eps
   let q5917 := RankCircuits.Cash.Proof.node q5633 (RankCircuits.Cash.Proof.node q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5916))
   have q5918 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5803
   have q5919 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5632 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q5920 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5916
   have q5921 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1110 (@RankCircuits.Cash.Proof.azl ℝ q5 q5920)
   have q5922 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5919 q5921 (@RankCircuits.Cash.Proof.azl ℝ q5 q5920)
   have q5923 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q5630 q1101 q5918 q4314 (@RankCircuits.Cash.Proof.aj ℝ q5 q5633 q1107) q5922
   have q5924 := @RankCircuits.Cash.L.weaken ℝ _ q5803 1 3 rfl (RankCircuits.Cash.L.refute _ _ q5808)
   have q5925 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5916 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q5926 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1223 q5925 q134
   have q5927 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5636 q5926 q134
   have q5929 := fun (q5915 : RankCircuits.Cash.L.D q5917 3) => RankCircuits.Cash.L.orClash _ _ _ _ q5923 q5924 (RankCircuits.Cash.L.negD _ _ _ q5927 q5915)
   have q5930 := @RankCircuits.Cash.L.unpackD ℝ q5 q5917 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q5929)
   have q5931 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5632) rfl
   have q5932 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q5933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5916) rfl
   have q5934 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5932 q5933 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q5935 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q5632
   let q5936 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q5916
   have q5937 := @RankCircuits.Cash.Proof.aj ℝ q5 q5935 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1106) q5936)
   have q5938 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5931 q5934 q5937
   have q5939 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨0, 10000, 0⟩) (⟨256, 0, 0⟩) (⟨0, 9744, 0⟩) rfl
   let q5940 := RankCircuits.Cash.Proof.leaf ⟨0, 9744, 0⟩ q1106
   have q5941 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5939 (@RankCircuits.Cash.Proof.aj ℝ q5 q5940 q5936)
   let q5942 := RankCircuits.Cash.Proof.node q5940 q5936
   have q5943 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5941 (@RankCircuits.Cash.Proof.aj ℝ q5 q5935 q5942)
   let q5944 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q1104
   have q5945 := @RankCircuits.Cash.Proof.aj ℝ q5 q5944 (RankCircuits.Cash.Proof.node q5935 q5942)
   have q5946 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5943 q5945
   have q5947 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl
   have q5948 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1104) rfl
   have q5949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q5950 := @RankCircuits.Cash.Proof.aj ℝ q5 q5944 (RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ q1106)
   have q5951 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5948 q5949 q5950
   have q5952 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3036 q5947 q5951
   have q5953 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q5952 (RankCircuits.Cash.Proof.heqMul _ _ _ q5930 q5938) q5946
   have q5954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39999999999996, 0⟩) (⟨0, 39999999999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2357) rfl
   have q5955 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 39999999999996, 0⟩) (⟨19999999999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1741) rfl
   let q5956 := RankCircuits.Cash.Proof.leaf ⟨0, 39999999999996, 0⟩ q2357
   let q5957 := RankCircuits.Cash.Proof.leaf ⟨19999999999998, 0, 0⟩ q1741
   have q5958 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5954 q5955 (@RankCircuits.Cash.Proof.aj ℝ q5 q5956 q5957)
   let q5959 := RankCircuits.Cash.Proof.node q5942 q5957
   have q5960 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5942 q5957) (@RankCircuits.Cash.Proof.aj ℝ q5 q5935 q5959)
   let q5961 := RankCircuits.Cash.Proof.node q5944 q5956
   have q5962 := @RankCircuits.Cash.Proof.aj ℝ q5 q5961 (RankCircuits.Cash.Proof.node q5935 q5959)
   have q5963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5944 q5956) q5960 q5962
   have q5964 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q5953 (RankCircuits.Cash.Proof.heqMul _ _ _ q3079 q5958) q5963
   have q5965 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨128, 0, 0⟩) (⟨0, 9744, 0⟩) (⟨0, 9616, 0⟩) rfl
   let q5966 := RankCircuits.Cash.Proof.leaf ⟨0, 9616, 0⟩ q1106
   have q5967 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5965 (@RankCircuits.Cash.Proof.aj ℝ q5 q5966 q5936)
   let q5968 := RankCircuits.Cash.Proof.node q5966 q5936
   have q5969 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q5967 (@RankCircuits.Cash.Proof.aj ℝ q5 q5968 q5957)
   let q5970 := RankCircuits.Cash.Proof.node q5968 q5957
   have q5971 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5969 (@RankCircuits.Cash.Proof.aj ℝ q5 q5905 q5970)
   let q5972 := RankCircuits.Cash.Proof.node q5905 q5970
   have q5973 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5971 (@RankCircuits.Cash.Proof.aj ℝ q5 q5935 q5972)
   let q5974 := RankCircuits.Cash.Proof.node q5935 q5972
   have q5975 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5973 (@RankCircuits.Cash.Proof.aj ℝ q5 q5974 q5910)
   let q5976 := RankCircuits.Cash.Proof.node q5956 q534
   have q5977 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q534 q5956) (@RankCircuits.Cash.Proof.aj ℝ q5 q5944 q5976)
   let q5978 := RankCircuits.Cash.Proof.node q5944 q5976
   have q5979 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q5977 (@RankCircuits.Cash.Proof.aj ℝ q5 q5902 q5978)
   let q5980 := RankCircuits.Cash.Proof.node q5902 q5978
   have q5981 := @RankCircuits.Cash.Proof.aj ℝ q5 q5980 (RankCircuits.Cash.Proof.node q5974 q5910)
   have q5982 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5979 q5975 q5981
   let q5984 := RankCircuits.Cash.Proof.node q5758 q5766
   let q5985 := RankCircuits.Cash.Proof.node q5984 q5972
   have q5986 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5984 q5972) (@RankCircuits.Cash.Proof.aj ℝ q5 q5935 q5985)
   let q5987 := RankCircuits.Cash.Proof.node q5767 q5910
   have q5988 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5767 q5910) (@RankCircuits.Cash.Proof.aj ℝ q5 q5987 q5759)
   let q5989 := RankCircuits.Cash.Proof.node q5935 q5985
   let q5990 := RankCircuits.Cash.Proof.node q5987 q5759
   have q5991 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q5986 q5988 (@RankCircuits.Cash.Proof.aj ℝ q5 q5989 q5990)
   have q5992 := @RankCircuits.Cash.Proof.aj ℝ q5 q5980 (RankCircuits.Cash.Proof.node q5989 q5990)
   have q5993 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5991 q5992
   let q5995 := RankCircuits.Cash.Proof.node q5891 q5657
   have q5996 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5657 q5891) (@RankCircuits.Cash.Proof.aj ℝ q5 q5898 q5995)
   let q5997 := RankCircuits.Cash.Proof.node q5898 q5995
   have q5998 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q5996 (@RankCircuits.Cash.Proof.aj ℝ q5 q5786 q5997)
   have q5999 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5786 q5997) q5689
   have q6000 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q5998 q5999
   have q6001 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q537 (@RankCircuits.Cash.Proof.azr ℝ q5 q5956)
   have q6002 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6001 (@RankCircuits.Cash.Proof.aj ℝ q5 q5944 q5956)
   have q6003 := @RankCircuits.Cash.Proof.left1 ℝ _ q5716 q540 q5978 q5961 (RankCircuits.Cash.Proof.node q5716 q5961) q6002 (@RankCircuits.Cash.Proof.aj ℝ q5 q5716 q5961)
   have q6004 := @RankCircuits.Cash.Proof.aj ℝ q5 q5699 (RankCircuits.Cash.Proof.node q5716 q5961)
   have q6005 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6003 q6004
   have q6006 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6000 q6005 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6007 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5632 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q6008 := @RankCircuits.Cash.Proof.left1 ℝ _ q5623 q5648 q5935 RankCircuits.Cash.Proof.z q5623 q6007 (@RankCircuits.Cash.Proof.azr ℝ q5 q5623)
   let q6009 := RankCircuits.Cash.Proof.node q5658 q5623
   have q6010 := @RankCircuits.Cash.Proof.left1 ℝ _ q5658 q5650 q5935 q5623 q6009 q6008 (@RankCircuits.Cash.Proof.aj ℝ q5 q5658 q5623)
   have q6011 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6010 (@RankCircuits.Cash.Proof.aj ℝ q5 q6009 q5670)
   let q6012 := RankCircuits.Cash.Proof.node q6009 q5670
   have q6013 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6011 (@RankCircuits.Cash.Proof.aj ℝ q5 q5601 q6012)
   have q6014 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5601 q6012) q5737
   have q6015 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6013 q6014
   have q6016 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨16384, 0, 0⟩) (⟨0, 9616, 0⟩) (⟨6768, 0, 0⟩) rfl
   let q6017 := RankCircuits.Cash.Proof.leaf ⟨6768, 0, 0⟩ q1106
   have q6018 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6016 (@RankCircuits.Cash.Proof.aj ℝ q5 q6017 q5936)
   let q6019 := RankCircuits.Cash.Proof.node q6017 q5936
   have q6020 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6018 (@RankCircuits.Cash.Proof.aj ℝ q5 q6019 q5957)
   let q6021 := RankCircuits.Cash.Proof.node q6019 q5957
   have q6022 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6020 (@RankCircuits.Cash.Proof.aj ℝ q5 q5905 q6021)
   have q6023 := @RankCircuits.Cash.Proof.aj ℝ q5 q5984 (RankCircuits.Cash.Proof.node q5905 q6021)
   have q6024 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6022 q6023
   have q6025 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6015 q6024 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6026 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2953 (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) rfl
   have q6027 := @RankCircuits.Cash.Proof.right0 ℝ _ q2964 q5764 q3149 RankCircuits.Cash.Proof.z q5764 q6026 (@RankCircuits.Cash.Proof.azl ℝ q5 q5764)
   have q6028 := @RankCircuits.Cash.Proof.right1 ℝ _ q5822 q580 q2764 RankCircuits.Cash.Proof.z q5822 q3121 (@RankCircuits.Cash.Proof.azr ℝ q5 q5822)
   let q6029 := RankCircuits.Cash.Proof.node q5701 q5843
   have q6030 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5701 q5843) q6028 (@RankCircuits.Cash.Proof.aj ℝ q5 q6029 q5822)
   let q6031 := RankCircuits.Cash.Proof.node q6029 q5822
   have q6032 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6027 q6030 (@RankCircuits.Cash.Proof.aj ℝ q5 q5764 q6031)
   have q6033 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5764 q6031) (RankCircuits.Cash.Proof.node q5759 q5673)
   have q6034 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6032 (@RankCircuits.Cash.Proof.ajs ℝ q5 q5673 q5759) q6033
   have q6035 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6025 q6034 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6036 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6006 q6035 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6038 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨24022651003668807561612837879, 0, 2499⟩) rfl
   have q6039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24022651003668807561612837879, 0, 2499⟩) (⟨0, 24022651003668807561612837879, 2499⟩) q31 rfl
   have q6040 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24022651003668807561612837879, 0, 2499⟩) (⟨13862943799998613605620000, 0, 0⟩) q150 rfl
   have q6041 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6039 q6040 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6042 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3173 q6038 q6041
   have q6043 := @RankCircuits.Cash.Proof.ajs ℝ q5 q4470 (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps)
   have q6044 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q4470) (RankCircuits.Cash.Proof.leaf
     ⟨13862943799998613605620000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q6045 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6043 q6044
   have q6046 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3155 q3160) q6042 q6045
   let q6047 := RankCircuits.Cash.Proof.leaf ⟨0, 8000000000, 0⟩ q1395
   let q6048 := RankCircuits.Cash.Proof.node q6047 q3159
   have q6049 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q3159 q6047) (@RankCircuits.Cash.Proof.aj ℝ q5 q3158 q6048)
   let q6050 := RankCircuits.Cash.Proof.node q3158 q6048
   have q6051 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6050
   have q6052 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6049 q6051
   let q6053 := RankCircuits.Cash.Proof.leaf ⟨4000000000, 0, 0⟩ q2970
   have q6054 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨13862943799998613605620000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6053
   have q6055 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6050) (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨13862943799998613605620000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6053)
   have q6056 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6052 q6054 q6055
   have q6057 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8000000000, 0⟩) (⟨0, 8000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1395) rfl
   have q6058 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8000000000, 0⟩) (⟨4000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2970) rfl
   have q6059 := @RankCircuits.Cash.Proof.mulL ℝ _ q1396 q3201 (RankCircuits.Cash.Proof.leaf ⟨0, 8000000000, 0⟩ RankCircuits.Cash.Proof.eps) q6047 q6053 (RankCircuits.Cash.Proof.node q6047 q6053) q6057 q6058
     (@RankCircuits.Cash.Proof.aj ℝ q5 q6047 q6053)
   have q6060 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q6046 (RankCircuits.Cash.Proof.heqMul _ _ _ q3204 q6059) q6056
   have q6061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16000000000, 0, 0⟩) (⟨16000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q635) rfl
   have q6062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16000000000, 0, 0⟩) (⟨0, 32000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3280) rfl
   let q6063 := RankCircuits.Cash.Proof.leaf ⟨16000000000, 0, 0⟩ q635
   let q6064 := RankCircuits.Cash.Proof.leaf ⟨0, 32000000000, 0⟩ q3280
   have q6065 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6061 q6062 (@RankCircuits.Cash.Proof.aj ℝ q5 q6063 q6064)
   have q6066 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2646) rfl
   have q6067 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20480000, 0⟩) (⟨10240000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q978) rfl
   let q6068 := RankCircuits.Cash.Proof.leaf ⟨0, 20480000, 0⟩ q2646
   let q6069 := RankCircuits.Cash.Proof.leaf ⟨10240000, 0, 0⟩ q978
   have q6070 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6066 q6067 (@RankCircuits.Cash.Proof.aj ℝ q5 q6068 q6069)
   let q6071 := RankCircuits.Cash.Proof.node q6063 q6069
   have q6072 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6063 q6069) (@RankCircuits.Cash.Proof.aj ℝ q5 q6071 q6064)
   have q6073 := @RankCircuits.Cash.Proof.aj ℝ q5 q6068 (RankCircuits.Cash.Proof.node q6071 q6064)
   have q6074 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6072 q6073
   have q6075 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3285 q6065) (RankCircuits.Cash.Proof.heqMul _ _ _ q3303 q6070) q6074
   let q6076 := RankCircuits.Cash.Proof.leaf ⟨2560000, 0, 0⟩ q3261
   let q6077 := RankCircuits.Cash.Proof.node q6076 q6071
   have q6078 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6076 q6071) (@RankCircuits.Cash.Proof.aj ℝ q5 q6077 q6064)
   let q6079 := RankCircuits.Cash.Proof.node q6077 q6064
   have q6080 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6078 (@RankCircuits.Cash.Proof.aj ℝ q5 q6068 q6079)
   let q6081 := RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ q1674
   have q6082 := @RankCircuits.Cash.Proof.aj ℝ q5 q6081 (RankCircuits.Cash.Proof.node q6068 q6079)
   have q6083 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6080 q6082
   have q6084 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1674) rfl
   have q6085 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   have q6086 := @RankCircuits.Cash.Proof.mulL ℝ _ q1675 q3270 (RankCircuits.Cash.Proof.leaf ⟨0, 5120000, 0⟩ RankCircuits.Cash.Proof.eps) q6081 q6076 (RankCircuits.Cash.Proof.node q6081 q6076) q6084 q6085
     (@RankCircuits.Cash.Proof.aj ℝ q5 q6081 q6076)
   have q6087 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3273 q6086) q6075 q6083
   let q6089 := RankCircuits.Cash.Proof.node q4378 (RankCircuits.Cash.Proof.node q16 q236)
   have q6090 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q29 q19 q4380 q24 (@RankCircuits.Cash.Proof.ajs ℝ _ q641 _) (@RankCircuits.Cash.Proof.left1 ℝ _ q4378 _ _ _ q4378 (@RankCircuits.Cash.Proof.both ℝ _ q16 q236 _ q641 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) q232 q134) (@RankCircuits.Cash.Proof.azr ℝ q5 q4378))
   have q6095 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4377) (@Eq.refl Bool true)
   have q6096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q15) (@Eq.refl Bool true)
   let q6097 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q6098 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6096 q2863 (@RankCircuits.Cash.Proof.aj ℝ q5 q6097 q641)
   let q6099 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4377
   have q6100 := @RankCircuits.Cash.Proof.aj ℝ q5 q6099 (RankCircuits.Cash.Proof.node q6097 q641)
   have q6101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6095 q6098 q6100
   let q6103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5857) 1 RankCircuits.Cash.Proof.eps
   let q6104 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q5581 q1107) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6103)
   have q6105 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q5857
   have q6106 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5580 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q6107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6106 q1110 q134
   let q6108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6103
   have q6109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6107 (@RankCircuits.Cash.Proof.azl ℝ q5 q6108)
   have q6110 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q5578 q1101 q6105 q4330 (@RankCircuits.Cash.Proof.aj ℝ q5 q5581 q1107) q6109
   have q6111 := @RankCircuits.Cash.L.weaken ℝ _ q5857 1 3 rfl (RankCircuits.Cash.L.refute _ _ q5868)
   have q6113 := fun (q6102 : RankCircuits.Cash.L.D q6104 3) => RankCircuits.Cash.L.orClash _ _ _ _ q6110 q6111 (@RankCircuits.Cash.L.negD ℝ _ q6104 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q6108 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q5581 q1107 _ q1112 _ _ _ q5584 q1223 q134) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6103 _ _ (@Eq.refl Bool true)) q134) q6102)
   have q6114 := @RankCircuits.Cash.L.unpackD ℝ q5 q6104 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q6113)
   have q6115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6103) rfl
   have q6116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5580) rfl
   have q6117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q6118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6116 q6117 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q6119 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q5580
   let q6120 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1106
   let q6121 := RankCircuits.Cash.Proof.node q6119 q6120
   let q6122 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q6103
   have q6123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6118 q6115 (@RankCircuits.Cash.Proof.aj ℝ q5 q6121 q6122)
   let q6124 := RankCircuits.Cash.Proof.node q6097 q6122
   have q6125 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6097 q6122) (@RankCircuits.Cash.Proof.aj ℝ q5 q6124 q641)
   let q6126 := RankCircuits.Cash.Proof.node q6124 q641
   have q6127 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6125 (@RankCircuits.Cash.Proof.aj ℝ q5 q6121 q6126)
   have q6128 := @RankCircuits.Cash.Proof.aj ℝ q5 q6099 (RankCircuits.Cash.Proof.node q6121 q6126)
   have q6129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6127 q6128
   have q6131 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q4599 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6132 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4599 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q6133 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q4599
   have q6134 := @RankCircuits.Cash.Proof.left0 ℝ _ q4606 q5843 q6133 RankCircuits.Cash.Proof.z q5843 q6132 (@RankCircuits.Cash.Proof.azl ℝ q5 q5843)
   have q6135 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q4595 q5845 q4342 q6131 q6134
   have q6136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6132 q5881 q134
   have q6137 := RankCircuits.Cash.L.negD _ _ 4 q6136 (RankCircuits.Cash.L.packD _ _ q6135)
   have q6138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4599) rfl
   have q6139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5842) rfl
   let q6140 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5842
   have q6141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6138 q6139 (@RankCircuits.Cash.Proof.aj ℝ q5 q4600 q6140)
   have q6142 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q6141 q6137
   have q6143 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q4600 q6140) RankCircuits.Cash.Proof.Kind.eq q6142
   have q6144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4599) rfl
   have q6145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5842) rfl
   have q6146 := @RankCircuits.Cash.Proof.mulL ℝ _ q4600 q6140 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q6133 q5847 (RankCircuits.Cash.Proof.node q6133 q5847) q6144 q6145
     (@RankCircuits.Cash.Proof.aj ℝ q5 q6133 q5847)
   have q6147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096000000000, 0⟩) (⟨0, 4096000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2405) rfl
   have q6148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096000000000, 0⟩) (⟨2048000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2168) rfl
   let q6149 := RankCircuits.Cash.Proof.leaf ⟨0, 4096000000000, 0⟩ q2405
   let q6150 := RankCircuits.Cash.Proof.leaf ⟨2048000000000, 0, 0⟩ q2168
   have q6151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6147 q6148 (@RankCircuits.Cash.Proof.aj ℝ q5 q6149 q6150)
   let q6152 := RankCircuits.Cash.Proof.node q5847 q6150
   have q6153 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6133 q6149) q6152
   have q6154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6133 q6149) (@RankCircuits.Cash.Proof.aj ℝ q5 q5847 q6150) q6153
   have q6155 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q6143 q6146) (RankCircuits.Cash.Proof.heqMul _ _ _ q3401 q6151) q6154
   have q6156 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000000, 0, 0⟩) rfl
   have q6157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1924) rfl
   have q6158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q6159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6157 q6158 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6160 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3365 q6156 q6159
   let q6161 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q1924
   let q6162 := RankCircuits.Cash.Proof.node q6161 q6149
   have q6163 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6161 q6149) (@RankCircuits.Cash.Proof.aj ℝ q5 q6133 q6162)
   let q6164 := RankCircuits.Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q980
   let q6165 := RankCircuits.Cash.Proof.node q6164 q6152
   have q6166 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6133 q6162) q6165
   have q6167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6163 (@RankCircuits.Cash.Proof.aj ℝ q5 q6164 q6152) q6166
   have q6168 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q6160 q6155 q6167
   let q6169 := RankCircuits.Cash.Proof.node q6099 q6133
   have q6170 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6099 q6133) (@RankCircuits.Cash.Proof.aj ℝ q5 q6169 q6162)
   let q6171 := RankCircuits.Cash.Proof.node q6124 q6165
   have q6172 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6124 q6165) (@RankCircuits.Cash.Proof.aj ℝ q5 q6171 q641)
   let q6173 := RankCircuits.Cash.Proof.node q6171 q641
   have q6174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6172 (@RankCircuits.Cash.Proof.aj ℝ q5 q6121 q6173)
   let q6175 := RankCircuits.Cash.Proof.node q6169 q6162
   have q6176 := @RankCircuits.Cash.Proof.aj ℝ q5 q6175 (RankCircuits.Cash.Proof.node q6121 q6173)
   have q6177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6170 q6174 q6176
   have q6179 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q5916 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6180 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5916 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6181 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q5916) q5795 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q5916) RankCircuits.Cash.Proof.z q5795 q6180 (@RankCircuits.Cash.Proof.azl ℝ q5 q5795)
   have q6182 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q5918 q5794 q4317 q6179 q6181
   have q6183 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5792 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6180 q6183 q134
   have q6185 := RankCircuits.Cash.L.negD _ _ 4 q6184 (RankCircuits.Cash.L.packD _ _ q6182)
   have q6186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5916) rfl
   have q6187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5792) rfl
   have q6188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6186 q6187 (@RankCircuits.Cash.Proof.aj ℝ _ q5920 _)
   have q6189 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q6188 q6185
   have q6190 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q5920 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5792)) RankCircuits.Cash.Proof.Kind.eq q6189
   have q6191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5916) rfl
   have q6192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨256, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5792) rfl
   have q6193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6191 q6192 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q6195 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q5916
   let q6196 := RankCircuits.Cash.Proof.node q6120 q6195
   have q6197 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6120 q6195) (@RankCircuits.Cash.Proof.aj ℝ q5 q3413 q6196)
   let q6198 := RankCircuits.Cash.Proof.node q3413 q6196
   have q6199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6197 (@RankCircuits.Cash.Proof.aj ℝ q5 q6119 q6198)
   let q6200 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q5792
   let q6201 := RankCircuits.Cash.Proof.node q6171 q6200
   have q6202 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6171 q6200) (@RankCircuits.Cash.Proof.aj ℝ q5 q605 q6201)
   let q6203 := RankCircuits.Cash.Proof.node q605 q6201
   have q6204 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6202 (@RankCircuits.Cash.Proof.aj ℝ q5 q6203 q641)
   let q6205 := RankCircuits.Cash.Proof.node q6119 q6198
   let q6206 := RankCircuits.Cash.Proof.node q6203 q641
   have q6207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6199 q6204 (@RankCircuits.Cash.Proof.aj ℝ q5 q6205 q6206)
   have q6208 := @RankCircuits.Cash.Proof.aj ℝ q5 q6175 (RankCircuits.Cash.Proof.node q6205 q6206)
   have q6209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6207 q6208
   let q6211 := RankCircuits.Cash.Proof.node q6119 q6068
   have q6212 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6068 q6119) (@RankCircuits.Cash.Proof.aj ℝ q5 q6211 q6198)
   let q6213 := RankCircuits.Cash.Proof.node q6077 q6201
   have q6214 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6077 q6201) (@RankCircuits.Cash.Proof.aj ℝ q5 q605 q6213)
   let q6215 := RankCircuits.Cash.Proof.node q605 q6213
   let q6216 := RankCircuits.Cash.Proof.node q6064 q641
   have q6217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6214 (@RankCircuits.Cash.Proof.aj ℝ q5 q6064 q641) (@RankCircuits.Cash.Proof.aj ℝ q5 q6215 q6216)
   let q6218 := RankCircuits.Cash.Proof.node q6211 q6198
   let q6219 := RankCircuits.Cash.Proof.node q6215 q6216
   have q6220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6212 q6217 (@RankCircuits.Cash.Proof.aj ℝ q5 q6218 q6219)
   let q6221 := RankCircuits.Cash.Proof.node q6081 q6161
   have q6222 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6081 q6161) (@RankCircuits.Cash.Proof.aj ℝ q5 q6221 q6149)
   let q6223 := RankCircuits.Cash.Proof.node q6221 q6149
   have q6224 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6222 (@RankCircuits.Cash.Proof.aj ℝ q5 q6169 q6223)
   have q6225 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6169 q6223) (RankCircuits.Cash.Proof.node q6218 q6219)
   have q6226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6224 q6220 q6225
   have q6228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2735) rfl
   have q6229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2259) rfl
   let q6230 := RankCircuits.Cash.Proof.leaf ⟨0, 320000, 0⟩ q2735
   let q6231 := RankCircuits.Cash.Proof.leaf ⟨160000, 0, 0⟩ q2259
   have q6232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6228 q6229 (@RankCircuits.Cash.Proof.aj ℝ q5 q6230 q6231)
   have q6233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000, 0⟩) (⟨0, 40000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q749) rfl
   have q6234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1503) rfl
   let q6235 := RankCircuits.Cash.Proof.leaf ⟨0, 40000, 0⟩ q749
   let q6236 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q1503
   have q6237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6233 q6234 (@RankCircuits.Cash.Proof.aj ℝ q5 q6235 q6236)
   let q6238 := RankCircuits.Cash.Proof.node q6231 q6236
   have q6239 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6231 q6236) (@RankCircuits.Cash.Proof.aj ℝ q5 q6230 q6238)
   have q6240 := @RankCircuits.Cash.Proof.aj ℝ q5 q6235 (RankCircuits.Cash.Proof.node q6230 q6238)
   have q6241 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6239 q6240
   have q6242 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3445 q6232) (RankCircuits.Cash.Proof.heqMul _ _ _ q3464 q6237) q6241
   have q6243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327680000, 0⟩) (⟨0, 327680000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1543) rfl
   have q6244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327680000, 0⟩) (⟨0, 327680000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q980) rfl
   have q6245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 327680000, 0⟩) (⟨327680000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2005) rfl
   let q6246 := RankCircuits.Cash.Proof.leaf ⟨0, 327680000, 0⟩ q980
   let q6247 := RankCircuits.Cash.Proof.leaf ⟨327680000, 0, 0⟩ q2005
   have q6248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6244 q6245 (@RankCircuits.Cash.Proof.aj ℝ q5 q6246 q6247)
   let q6249 := RankCircuits.Cash.Proof.leaf ⟨0, 327680000, 0⟩ q1543
   have q6250 := @RankCircuits.Cash.Proof.aj ℝ q5 q6249 (RankCircuits.Cash.Proof.node q6246 q6247)
   have q6251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6243 q6248 q6250
   let q6252 := RankCircuits.Cash.Proof.node q6238 q6247
   have q6253 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6238 q6247) (@RankCircuits.Cash.Proof.aj ℝ q5 q6246 q6252)
   let q6254 := RankCircuits.Cash.Proof.node q6246 q6252
   have q6255 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6253 (@RankCircuits.Cash.Proof.aj ℝ q5 q6230 q6254)
   have q6256 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6235 q6249) (RankCircuits.Cash.Proof.node q6230 q6254)
   have q6257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6235 q6249) q6255 q6256
   have q6258 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q6242 (RankCircuits.Cash.Proof.heqMul _ _ _ q3508 q6251) q6257
   let q6259 := RankCircuits.Cash.Proof.node q6235 q6133
   have q6260 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6133 q6235) (@RankCircuits.Cash.Proof.aj ℝ q5 q6099 q6259)
   let q6261 := RankCircuits.Cash.Proof.node q6099 q6259
   have q6262 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6260 (@RankCircuits.Cash.Proof.aj ℝ q5 q6261 q6249)
   have q6263 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6261 q6249) q6223
   have q6264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6262 q6263
   have q6265 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨1000000000, 0, 0⟩) (⟨0, 327680000, 0⟩) (⟨672320000, 0, 0⟩) rfl
   let q6266 := RankCircuits.Cash.Proof.leaf ⟨672320000, 0, 0⟩ q980
   have q6267 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6265 (@RankCircuits.Cash.Proof.aj ℝ q5 q6266 q6152)
   let q6268 := RankCircuits.Cash.Proof.node q6266 q6152
   have q6269 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6267 (@RankCircuits.Cash.Proof.aj ℝ q5 q6124 q6268)
   let q6270 := RankCircuits.Cash.Proof.node q6124 q6268
   have q6271 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6269 (@RankCircuits.Cash.Proof.aj ℝ q5 q6270 q6200)
   let q6272 := RankCircuits.Cash.Proof.node q6270 q6200
   have q6273 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6271 (@RankCircuits.Cash.Proof.aj ℝ q5 q6077 q6272)
   let q6274 := RankCircuits.Cash.Proof.node q6077 q6272
   have q6275 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6273 (@RankCircuits.Cash.Proof.aj ℝ q5 q6274 q6252)
   let q6276 := RankCircuits.Cash.Proof.node q6274 q6252
   have q6277 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6275 (@RankCircuits.Cash.Proof.aj ℝ q5 q605 q6276)
   let q6278 := RankCircuits.Cash.Proof.node q605 q6276
   have q6279 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6277 (@RankCircuits.Cash.Proof.aj ℝ q5 q6278 q6216)
   let q6280 := RankCircuits.Cash.Proof.node q6211 q6230
   have q6281 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6211 q6230) (@RankCircuits.Cash.Proof.aj ℝ q5 q6280 q6198)
   let q6282 := RankCircuits.Cash.Proof.node q6280 q6198
   have q6283 := @RankCircuits.Cash.Proof.aj ℝ q5 q6282 (RankCircuits.Cash.Proof.node q6278 q6216)
   have q6284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6281 q6279 q6283
   have q6285 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6264 q6284 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6287 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6099
   let q6288 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6099
   have q6289 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6287 (@RankCircuits.Cash.Proof.aj ℝ q5 q6288 q6259)
   let q6290 := RankCircuits.Cash.Proof.node q3159 q6249
   have q6291 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3159 q6249) (@RankCircuits.Cash.Proof.aj ℝ q5 q6047 q6290)
   let q6292 := RankCircuits.Cash.Proof.node q6047 q6290
   have q6293 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6291 (@RankCircuits.Cash.Proof.aj ℝ q5 q3158 q6292)
   let q6294 := RankCircuits.Cash.Proof.node q6288 q6259
   let q6295 := RankCircuits.Cash.Proof.node q3158 q6292
   have q6296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6289 q6293 (@RankCircuits.Cash.Proof.aj ℝ q5 q6294 q6295)
   have q6297 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6294 q6295) q6223
   have q6298 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6296 q6297
   have q6299 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨13862943799998613605620000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q605
   let q6300 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨13862943799998613605620000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q6301 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6299 (@RankCircuits.Cash.Proof.aj ℝ q5 q6300 q6053)
   let q6302 := RankCircuits.Cash.Proof.node q6300 q6053
   have q6303 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6301 (@RankCircuits.Cash.Proof.aj ℝ q5 q6302 q6276)
   let q6304 := RankCircuits.Cash.Proof.node q6302 q6276
   have q6305 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6303 (@RankCircuits.Cash.Proof.aj ℝ q5 q6304 q6216)
   have q6306 := @RankCircuits.Cash.Proof.aj ℝ q5 q6282 (RankCircuits.Cash.Proof.node q6304 q6216)
   have q6307 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6305 q6306
   have q6308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6298 q6307 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2171) rfl
   have q6311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024000000000, 0⟩) (⟨1024000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2210) rfl
   have q6312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024000000000, 0⟩) (⟨0, 1024000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q6313 := RankCircuits.Cash.Proof.leaf ⟨1024000000000, 0, 0⟩ q2210
   have q6314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6311 q6312 (@RankCircuits.Cash.Proof.aj ℝ q5 q6313 q1310)
   let q6315 := RankCircuits.Cash.Proof.leaf ⟨0, 1024000000000, 0⟩ q2171
   have q6316 := @RankCircuits.Cash.Proof.aj ℝ q5 q6315 (RankCircuits.Cash.Proof.node q6313 q1310)
   have q6317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6310 q6314 q6316
   have q6318 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q5608 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6319 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5608 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6320 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5750)
   have q6321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6319 q6320
   have q6322 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q5611 q5749 q4291 q6318 q6321
   have q6323 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5750 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6324 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q5608) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5750) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q5608) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q5750) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6319 q6323 q134
   have q6325 := RankCircuits.Cash.L.negD _ _ 4 q6324 (RankCircuits.Cash.L.packD _ _ q6322)
   have q6326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5608) rfl
   have q6327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5750) rfl
   let q6328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5750
   have q6329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6326 q6327 (@RankCircuits.Cash.Proof.aj ℝ q5 q5609 q6328)
   have q6330 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q6329 q6325
   have q6331 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q5609 q6328) RankCircuits.Cash.Proof.Kind.eq q6330
   have q6332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5608) rfl
   have q6333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16384, 0, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5750) rfl
   let q6334 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q5608
   let q6335 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q5750
   have q6336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6332 q6333 (@RankCircuits.Cash.Proof.aj ℝ q5 q6334 q6335)
   have q6337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 159999999999984, 0⟩) (⟨159999999999984, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2671) rfl
   have q6338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159999999999984, 0⟩) (⟨0, 159999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q822) rfl
   have q6339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159999999999984, 0⟩) (⟨0, 159999999999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q174) rfl
   let q6340 := RankCircuits.Cash.Proof.leaf ⟨0, 159999999999984, 0⟩ q822
   let q6341 := RankCircuits.Cash.Proof.leaf ⟨0, 159999999999984, 0⟩ q174
   have q6342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6338 q6339 (@RankCircuits.Cash.Proof.aj ℝ q5 q6340 q6341)
   let q6343 := RankCircuits.Cash.Proof.node q6340 q6341
   let q6344 := RankCircuits.Cash.Proof.leaf ⟨159999999999984, 0, 0⟩ q2671
   have q6345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6342 q6337 (@RankCircuits.Cash.Proof.aj ℝ q5 q6343 q6344)
   have q6346 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q6331 q6336) (RankCircuits.Cash.Proof.heqMul _ _ _ q3815 q6345) (@RankCircuits.Cash.Proof.right1 ℝ _ q6343 q6344 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q6334 q6335 q6344 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q6335 q6344) (@RankCircuits.Cash.Proof.aj ℝ _ q6334 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q6343 _))
   let q6347 := RankCircuits.Cash.Proof.node q6335 q6344
   let q6348 := RankCircuits.Cash.Proof.node q6313 q6347
   have q6349 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6313 q6347) (@RankCircuits.Cash.Proof.aj ℝ q5 q6348 q1310)
   let q6350 := RankCircuits.Cash.Proof.node q6348 q1310
   have q6351 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6349 (@RankCircuits.Cash.Proof.aj ℝ q5 q6334 q6350)
   let q6352 := RankCircuits.Cash.Proof.node q6343 q6315
   have q6353 := @RankCircuits.Cash.Proof.aj ℝ q5 q6352 (RankCircuits.Cash.Proof.node q6334 q6350)
   have q6354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6315 q6343) q6351 q6353
   have q6355 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3784 q6317) q6346 q6354
   let q6356 := RankCircuits.Cash.Proof.leaf ⟨1280000, 0, 0⟩ q1827
   let q6357 := RankCircuits.Cash.Proof.node q6356 q6348
   have q6358 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6356 q6348) (@RankCircuits.Cash.Proof.aj ℝ q5 q6357 q1310)
   let q6359 := RankCircuits.Cash.Proof.leaf ⟨0, 2560000, 0⟩ q3261
   let q6360 := RankCircuits.Cash.Proof.node q6357 q1310
   have q6361 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6358 (@RankCircuits.Cash.Proof.aj ℝ q5 q6359 q6360)
   let q6362 := RankCircuits.Cash.Proof.node q6359 q6360
   have q6363 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6361 (@RankCircuits.Cash.Proof.aj ℝ q5 q6334 q6362)
   have q6364 := @RankCircuits.Cash.Proof.aj ℝ q5 q6352 (RankCircuits.Cash.Proof.node q6334 q6362)
   have q6365 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6363 q6364
   have q6366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3261) rfl
   have q6367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560000, 0⟩) (⟨1280000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1827) rfl
   have q6368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6366 q6367 (@RankCircuits.Cash.Proof.aj ℝ q5 q6359 q6356)
   have q6369 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3677 q6368) q6355 q6365
   have q6370 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q6103 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6371 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6103 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q6372 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4983)
   have q6373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6371 q6372
   have q6374 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q6105 q4982 q4333 q6370 q6373
   have q6375 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4983 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6376 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q6103) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4983) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q6103) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q4983) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6371 q6375 q134
   have q6377 := RankCircuits.Cash.L.negD _ _ 4 q6376 (RankCircuits.Cash.L.packD _ _ q6374)
   have q6378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6103) rfl
   have q6379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4983) rfl
   let q6380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q4983
   have q6381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6378 q6379 (@RankCircuits.Cash.Proof.aj ℝ q5 q6108 q6380)
   have q6382 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q922 q6381 q6377
   have q6383 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q6108 q6380) RankCircuits.Cash.Proof.Kind.eq q6382
   have q6384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6103) rfl
   have q6385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4983) rfl
   let q6386 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q6103
   let q6387 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q4983
   have q6388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6384 q6385 (@RankCircuits.Cash.Proof.aj ℝ q5 q6386 q6387)
   have q6389 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨199999999999980000, 0, 0⟩) rfl
   have q6390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨199999999999980000, 0, 0⟩) (⟨0, 199999999999980000, 0⟩) q150 rfl
   have q6391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨199999999999980000, 0, 0⟩) (⟨4999999999999500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q152) rfl
   have q6392 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6390 q6391 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6393 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q3850 q6389 q6392
   have q6394 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 199999999999980000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6386
   let q6395 := RankCircuits.Cash.Proof.leaf ⟨4999999999999500, 0, 0⟩ q152
   let q6396 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 199999999999980000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6386
   let q6397 := RankCircuits.Cash.Proof.node q6395 q6387
   have q6398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6394 (@RankCircuits.Cash.Proof.aj ℝ q5 q6395 q6387) (@RankCircuits.Cash.Proof.aj ℝ q5 q6396 q6397)
   have q6399 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q6393 (RankCircuits.Cash.Proof.heqMul _ _ _ q6383 q6388) q6398
   have q6400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000000000, 0⟩) (⟨0, 64000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q2873) rfl
   have q6401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64000000000, 0⟩) (⟨32000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q3280) rfl
   let q6402 := RankCircuits.Cash.Proof.leaf ⟨0, 64000000000, 0⟩ q2873
   let q6403 := RankCircuits.Cash.Proof.leaf ⟨32000000000, 0, 0⟩ q3280
   have q6404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6400 q6401 (@RankCircuits.Cash.Proof.aj ℝ q5 q6402 q6403)
   have q6405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9999999999999, 0⟩) (⟨0, 9999999999999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
   have q6406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 9999999999999, 0⟩) (⟨9999999999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q231) rfl
   let q6407 := RankCircuits.Cash.Proof.leaf ⟨0, 9999999999999, 0⟩ q233
   let q6408 := RankCircuits.Cash.Proof.leaf ⟨9999999999999, 0, 0⟩ q231
   have q6409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6405 q6406 (@RankCircuits.Cash.Proof.aj ℝ q5 q6407 q6408)
   let q6410 := RankCircuits.Cash.Proof.node q6403 q6408
   have q6411 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6403 q6408) (@RankCircuits.Cash.Proof.aj ℝ q5 q6402 q6410)
   have q6412 := @RankCircuits.Cash.Proof.aj ℝ q5 q6407 (RankCircuits.Cash.Proof.node q6402 q6410)
   have q6413 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6411 q6412
   have q6414 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3869 q6404) (RankCircuits.Cash.Proof.heqMul _ _ _ q3878 q6409) q6413
   let q6415 := RankCircuits.Cash.Proof.node q6397 q6410
   have q6416 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6397 q6410) (@RankCircuits.Cash.Proof.aj ℝ q5 q6396 q6415)
   let q6417 := RankCircuits.Cash.Proof.node q6396 q6415
   have q6418 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6416 (@RankCircuits.Cash.Proof.aj ℝ q5 q6402 q6417)
   have q6419 := @RankCircuits.Cash.Proof.aj ℝ q5 q6407 (RankCircuits.Cash.Proof.node q6402 q6417)
   have q6420 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6418 q6419
   have q6421 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q6399 q6414 q6420
   let q6423 := RankCircuits.Cash.Proof.node q4848 (RankCircuits.Cash.Proof.node q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5149))
   have q6424 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4847 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q6425 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5149)
   have q6426 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1110 q6425
   have q6427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6424 q6426 q6425
   have q6428 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q4843 q1101 q5148 q4305 (@RankCircuits.Cash.Proof.aj ℝ q5 q4848 q1107) q6427
   have q6429 := @RankCircuits.Cash.L.weaken ℝ _ q4888 1 3 rfl (RankCircuits.Cash.L.refute _ _ q4900)
   have q6430 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4847 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6431 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q6432 := @RankCircuits.Cash.Proof.both ℝ _ q1107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5149) q1112 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q5149) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1223 q6431 q134
   have q6433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6430 q6432 q134
   have q6435 := fun (q6422 : RankCircuits.Cash.L.D q6423 3) => RankCircuits.Cash.L.orClash _ _ _ _ q6428 q6429 (RankCircuits.Cash.L.negD _ _ _ q6433 q6422)
   have q6436 := @RankCircuits.Cash.L.unpackD ℝ q5 q6423 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q6435)
   have q6437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q4847) rfl
   have q6438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1106) rfl
   have q6439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q5149) rfl
   let q6440 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q5149
   have q6441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6438 q6439 (@RankCircuits.Cash.Proof.aj ℝ q5 q2118 q6440)
   let q6442 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q4847
   have q6443 := @RankCircuits.Cash.Proof.aj ℝ q5 q6442 (RankCircuits.Cash.Proof.node q2118 q6440)
   have q6444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q6437 q6441 q6443
   have q6445 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨1024, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 9216, 0⟩) rfl
   let q6446 := RankCircuits.Cash.Proof.leaf ⟨0, 9216, 0⟩ q1106
   have q6447 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6445 (@RankCircuits.Cash.Proof.aj ℝ q5 q3958 q6446)
   let q6448 := RankCircuits.Cash.Proof.node q3958 q6446
   let q6449 := RankCircuits.Cash.Proof.node q6440 q3968
   have q6450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6447 (@RankCircuits.Cash.Proof.aj ℝ q5 q6440 q3968) (@RankCircuits.Cash.Proof.aj ℝ q5 q6448 q6449)
   let q6451 := RankCircuits.Cash.Proof.node q3937 q6442
   have q6452 := @RankCircuits.Cash.Proof.aj ℝ q5 q6451 (RankCircuits.Cash.Proof.node q6448 q6449)
   have q6453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6442 q3937) q6450 q6452
   have q6454 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q6436 q6444) q3972 q6453
   let q6455 := RankCircuits.Cash.Proof.node q6415 q6449
   have q6456 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6415 q6449) (@RankCircuits.Cash.Proof.aj ℝ q5 q6396 q6455)
   let q6457 := RankCircuits.Cash.Proof.node q6402 q6448
   let q6458 := RankCircuits.Cash.Proof.node q6396 q6455
   have q6459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6402 q6448) q6456 (@RankCircuits.Cash.Proof.aj ℝ q5 q6457 q6458)
   have q6460 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6451 q6407) (RankCircuits.Cash.Proof.node q6457 q6458)
   have q6461 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6407 q6451) q6459 q6460
   have q6462 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q6421 q6454 q6461
   have q6463 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨0, 1024000000000, 0⟩) (⟨9999999999999, 0, 0⟩) (⟨8975999999999, 0, 0⟩) rfl
   let q6464 := RankCircuits.Cash.Proof.leaf ⟨8975999999999, 0, 0⟩ q231
   have q6465 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6463 (@RankCircuits.Cash.Proof.aj ℝ q5 q6403 q6464)
   let q6466 := RankCircuits.Cash.Proof.node q6403 q6464
   have q6467 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6465 (@RankCircuits.Cash.Proof.aj ℝ q5 q6397 q6466)
   let q6468 := RankCircuits.Cash.Proof.node q6397 q6466
   have q6469 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6467 (@RankCircuits.Cash.Proof.aj ℝ q5 q6468 q6449)
   let q6470 := RankCircuits.Cash.Proof.node q6468 q6449
   have q6471 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6469 (@RankCircuits.Cash.Proof.aj ℝ q5 q6357 q6470)
   let q6472 := RankCircuits.Cash.Proof.node q6359 q6386
   have q6473 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 199999999999980000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6472
   have q6474 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6359 q6386) q6473
   let q6475 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 199999999999980000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q6472
   let q6476 := RankCircuits.Cash.Proof.node q6357 q6470
   have q6477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6474 q6471 (@RankCircuits.Cash.Proof.aj ℝ q5 q6475 q6476)
   let q6478 := RankCircuits.Cash.Proof.node q6334 q6402
   have q6479 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6334 q6402) (@RankCircuits.Cash.Proof.aj ℝ q5 q6478 q6448)
   let q6480 := RankCircuits.Cash.Proof.node q6478 q6448
   let q6481 := RankCircuits.Cash.Proof.node q6475 q6476
   have q6482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6479 q6477 (@RankCircuits.Cash.Proof.aj ℝ q5 q6480 q6481)
   let q6483 := RankCircuits.Cash.Proof.node q3937 q6343
   have q6484 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6343 q3937) (@RankCircuits.Cash.Proof.aj ℝ q5 q6483 q6442)
   let q6485 := RankCircuits.Cash.Proof.node q6483 q6442
   let q6486 := RankCircuits.Cash.Proof.node q6407 q6315
   have q6487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6484 (@RankCircuits.Cash.Proof.ajs ℝ q5 q6315 q6407) (@RankCircuits.Cash.Proof.aj ℝ q5 q6485 q6486)
   have q6488 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6485 q6486) (RankCircuits.Cash.Proof.node q6480 q6481)
   have q6489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6487 q6482 q6488
   have q6490 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q6369 q6462 q6489
   let q6491 := RankCircuits.Cash.Proof.node q3937 q6099
   have q6492 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6491
   have q6493 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q6099 q3937) q6492
   let q6494 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6491
   have q6495 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6493 (@RankCircuits.Cash.Proof.aj ℝ q5 q6494 q6259)
   let q6496 := RankCircuits.Cash.Proof.node q6494 q6259
   have q6497 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6495 (@RankCircuits.Cash.Proof.aj ℝ q5 q6496 q6343)
   let q6498 := RankCircuits.Cash.Proof.node q3158 q6442
   have q6499 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q3158 q6442) (@RankCircuits.Cash.Proof.aj ℝ q5 q6498 q6292)
   let q6500 := RankCircuits.Cash.Proof.node q6496 q6343
   let q6501 := RankCircuits.Cash.Proof.node q6498 q6292
   have q6502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6497 q6499 (@RankCircuits.Cash.Proof.aj ℝ q5 q6500 q6501)
   let q6503 := RankCircuits.Cash.Proof.node q6081 q6407
   have q6504 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6081 q6407) (@RankCircuits.Cash.Proof.aj ℝ q5 q6503 q6161)
   let q6505 := RankCircuits.Cash.Proof.node q6503 q6161
   let q6506 := RankCircuits.Cash.Proof.node q6315 q6149
   have q6507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6504 (@RankCircuits.Cash.Proof.ajs ℝ q5 q6149 q6315) (@RankCircuits.Cash.Proof.aj ℝ q5 q6505 q6506)
   have q6508 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6500 q6501) (RankCircuits.Cash.Proof.node q6505 q6506)
   have q6509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6502 q6507 q6508
   have q6510 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨16, 0, 0⟩) (⟨0, 9216, 0⟩) (⟨0, 9200, 0⟩) rfl
   let q6511 := RankCircuits.Cash.Proof.leaf ⟨0, 9200, 0⟩ q1106
   have q6512 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6510 (@RankCircuits.Cash.Proof.aj ℝ q5 q6511 q6195)
   let q6513 := RankCircuits.Cash.Proof.node q6511 q6195
   have q6514 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6512 (@RankCircuits.Cash.Proof.aj ℝ q5 q3413 q6513)
   let q6515 := RankCircuits.Cash.Proof.node q3413 q6513
   have q6516 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6514 (@RankCircuits.Cash.Proof.aj ℝ q5 q3958 q6515)
   let q6517 := RankCircuits.Cash.Proof.node q6211 q6334
   let q6518 := RankCircuits.Cash.Proof.node q6230 q6402
   have q6519 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q6211 q6334) (@RankCircuits.Cash.Proof.aj ℝ q5 q6230 q6402) (@RankCircuits.Cash.Proof.aj ℝ q5 q6517 q6518)
   have q6520 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6517 q6518) (RankCircuits.Cash.Proof.node q3958 q6515)
   have q6521 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6519 q6516 q6520
   have q6522 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3261 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
   have q6523 := @RankCircuits.Cash.Proof.left0 ℝ _ q6076 q6071 q6359 RankCircuits.Cash.Proof.z q6071 q6522 (@RankCircuits.Cash.Proof.azl ℝ q5 q6071)
   have q6524 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6103 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q6525 := @RankCircuits.Cash.Proof.left1 ℝ _ q6097 q6122 q6386 RankCircuits.Cash.Proof.z q6097 q6524 (@RankCircuits.Cash.Proof.azr ℝ q5 q6097)
   let q6526 := RankCircuits.Cash.Proof.node q6097 q6268
   have q6527 := @RankCircuits.Cash.Proof.left0 ℝ _ q6124 q6268 q6386 q6097 q6526 q6525 (@RankCircuits.Cash.Proof.aj ℝ q5 q6097 q6268)
   have q6528 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6527 (@RankCircuits.Cash.Proof.aj ℝ q5 q6526 q6200)
   let q6529 := RankCircuits.Cash.Proof.node q6526 q6200
   have q6530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6523 q6528 (@RankCircuits.Cash.Proof.aj ℝ q5 q6071 q6529)
   let q6531 := RankCircuits.Cash.Proof.node q6071 q6529
   have q6532 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6530 (@RankCircuits.Cash.Proof.aj ℝ q5 q6531 q6252)
   have q6533 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨13862943799998613605620000, 0, 0⟩) (⟨0, 199999999999980000, 0⟩) (⟨13862943599998613605640000, 0, 0⟩) rfl
   have q6534 := @RankCircuits.Cash.Proof.aj ℝ q5 q605 (RankCircuits.Cash.Proof.leaf ⟨13862943599998613605640000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q6535 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6533 q6534
   let q6536 := RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨13862943599998613605640000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q6537 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6535 (@RankCircuits.Cash.Proof.aj ℝ q5 q6536 q6053)
   have q6538 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6536 q6053) (RankCircuits.Cash.Proof.node q6531 q6252)
   have q6539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6537 q6532 q6538
   have q6540 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q3280 (⟨0, 32000000000, 0⟩) (⟨32000000000, 0, 0⟩) rfl
   have q6541 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q231 (⟨1, 0, 0⟩) (⟨8975999999999, 0, 0⟩) (⟨8976000000000, 0, 0⟩) rfl
   let q6542 := RankCircuits.Cash.Proof.leaf ⟨8976000000000, 0, 0⟩ q231
   have q6543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6540 q6541 (@RankCircuits.Cash.Proof.azl ℝ q5 q6542)
   have q6544 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6543 (@RankCircuits.Cash.Proof.aj ℝ q5 q6397 q6542)
   let q6545 := RankCircuits.Cash.Proof.node q6397 q6542
   have q6546 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6544 (@RankCircuits.Cash.Proof.aj ℝ q5 q6545 q6449)
   let q6547 := RankCircuits.Cash.Proof.node q6545 q6449
   have q6548 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6546 (@RankCircuits.Cash.Proof.aj ℝ q5 q6357 q6547)
   have q6549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6539 q6548 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6521 q6549 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6509 q6550 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6553 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q174 (⟨0, 319999999999968, 0⟩) (⟨0, 159999999999984, 0⟩) (⟨0, 479999999999952, 0⟩) rfl
   let q6554 := RankCircuits.Cash.Proof.leaf ⟨0, 479999999999952, 0⟩ q174
   have q6555 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6553 (@RankCircuits.Cash.Proof.aj ℝ q5 q6554 q5657)
   let q6556 := RankCircuits.Cash.Proof.node q5898 q6340
   let q6557 := RankCircuits.Cash.Proof.node q6554 q5657
   have q6558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5898 q6340) q6555 (@RankCircuits.Cash.Proof.aj ℝ q5 q6556 q6557)
   let q6559 := RankCircuits.Cash.Proof.node q6496 q5786
   let q6560 := RankCircuits.Cash.Proof.node q6556 q6557
   have q6561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5786 q6496) q6558 (@RankCircuits.Cash.Proof.aj ℝ q5 q6559 q6560)
   let q6562 := RankCircuits.Cash.Proof.node q6498 q5647
   have q6563 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q5647 q6498) (@RankCircuits.Cash.Proof.aj ℝ q5 q5603 q6562)
   let q6564 := RankCircuits.Cash.Proof.node q5603 q6562
   have q6565 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6563 (@RankCircuits.Cash.Proof.aj ℝ q5 q6564 q6292)
   have q6566 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6559 q6560) (RankCircuits.Cash.Proof.node q6564 q6292)
   have q6567 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6561 q6565 q6566
   let q6568 := RankCircuits.Cash.Proof.node q5699 q6407
   have q6569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5699 q6407) (@RankCircuits.Cash.Proof.aj ℝ q5 q6081 q6568)
   let q6570 := RankCircuits.Cash.Proof.node q6081 q6568
   have q6571 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6569 (@RankCircuits.Cash.Proof.aj ℝ q5 q6570 q6161)
   let q6572 := RankCircuits.Cash.Proof.node q5956 q6149
   have q6573 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5956 q6149) (@RankCircuits.Cash.Proof.aj ℝ q5 q5944 q6572)
   let q6574 := RankCircuits.Cash.Proof.node q5716 q6315
   let q6575 := RankCircuits.Cash.Proof.node q5944 q6572
   have q6576 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q5716 q6315) q6573 (@RankCircuits.Cash.Proof.aj ℝ q5 q6574 q6575)
   have q6577 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6570 q6161) (RankCircuits.Cash.Proof.node q6574 q6575)
   have q6578 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6571 q6576 q6577
   have q6579 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6567 q6578 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6580 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5580 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q6581 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2646 (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
   have q6582 := @RankCircuits.Cash.Proof.both ℝ _ q5600 q5597 q6119 q6068 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6580 q6581 q134
   have q6583 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5608 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
   have q6584 := @RankCircuits.Cash.Proof.left1 ℝ _ q5658 q5623 q6334 RankCircuits.Cash.Proof.z q5658 q6583 (@RankCircuits.Cash.Proof.azr ℝ q5 q5658)
   let q6585 := RankCircuits.Cash.Proof.node q5658 q5670
   have q6586 := @RankCircuits.Cash.Proof.left0 ℝ _ q6009 q5670 q6334 q5658 q6585 q6584 (@RankCircuits.Cash.Proof.aj ℝ q5 q5658 q5670)
   have q6587 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6582 q6586 (@RankCircuits.Cash.Proof.azl ℝ q5 q6585)
   have q6588 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2735 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
   have q6589 := @RankCircuits.Cash.Proof.left0 ℝ _ q5700 q2775 q6230 RankCircuits.Cash.Proof.z q2775 q6588 (@RankCircuits.Cash.Proof.azl ℝ q5 q2775)
   have q6590 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2873 (⟨64000000000, 0, 0⟩) (⟨0, 64000000000, 0⟩) rfl
   have q6591 := @RankCircuits.Cash.Proof.both ℝ _ q5734 q5721 q6230 q6402 q2775 RankCircuits.Cash.Proof.z q2775 q6589 q6590 (@RankCircuits.Cash.Proof.azr ℝ q5 q2775)
   have q6592 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q5601 q6012) q5737 q6517 q6518 q6585 q2775 (RankCircuits.Cash.Proof.node q6585 q2775) q6587 q6591 (@RankCircuits.Cash.Proof.aj ℝ q5 q6585 q2775)
   have q6593 := @RankCircuits.Cash.Proof.left0 ℝ _ q578 q5893 q3413 RankCircuits.Cash.Proof.z q5893 q607 (@RankCircuits.Cash.Proof.azl ℝ q5 q5893)
   let q6594 := RankCircuits.Cash.Proof.node q5840 q5893
   have q6595 := @RankCircuits.Cash.Proof.left1 ℝ _ q5840 (RankCircuits.Cash.Proof.node q578 q5893) q3413 q5893 q6594 q6593 (@RankCircuits.Cash.Proof.aj ℝ q5 q5840 q5893)
   have q6596 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q6595 (@RankCircuits.Cash.Proof.aj ℝ q5 q5832 q6594)
   have q6597 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1106 (⟨6768, 0, 0⟩) (⟨0, 9200, 0⟩) (⟨0, 2432, 0⟩) rfl
   have q6598 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5916 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q6599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6597 q6598 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let q6600 := RankCircuits.Cash.Proof.leaf ⟨0, 2432, 0⟩ q1106
   have q6601 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6599 (@RankCircuits.Cash.Proof.aj ℝ q5 q6600 q5957)
   let q6602 := RankCircuits.Cash.Proof.node q5832 q6594
   let q6603 := RankCircuits.Cash.Proof.node q6600 q5957
   have q6604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6596 q6601 (@RankCircuits.Cash.Proof.aj ℝ q5 q6602 q6603)
   have q6605 := @RankCircuits.Cash.Proof.left0 ℝ _ q2963 q5763 q3958 RankCircuits.Cash.Proof.z q5763 q4121 (@RankCircuits.Cash.Proof.azl ℝ q5 q5763)
   have q6606 := @RankCircuits.Cash.Proof.left1 ℝ _ q5758 q5766 q3958 q5763 (RankCircuits.Cash.Proof.node q5758 q5763) q6605 (@RankCircuits.Cash.Proof.aj ℝ q5 q5758 q5763)
   have q6607 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q5758 q5763) (RankCircuits.Cash.Proof.node q6602 q6603)
   have q6608 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6606 q6604 q6607
   have q6609 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6592 q6608 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6610 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2970 (⟨0, 4000000000, 0⟩) (⟨4000000000, 0, 0⟩) rfl
   have q6611 := @RankCircuits.Cash.Proof.right1 ℝ _ q6536 q6053 q5764 RankCircuits.Cash.Proof.z q6536 q6610 (@RankCircuits.Cash.Proof.azr ℝ q5 q6536)
   have q6612 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q980 (⟨0, 320000, 0⟩) (⟨672320000, 0, 0⟩) (⟨672000000, 0, 0⟩) rfl
   have q6613 := @RankCircuits.Cash.Proof.right0 ℝ _ q5847 q6150 q5843 RankCircuits.Cash.Proof.z q6150 q5881 (@RankCircuits.Cash.Proof.azl ℝ q5 q6150)
   let q6614 := RankCircuits.Cash.Proof.leaf ⟨672000000, 0, 0⟩ q980
   have q6615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6612 q6613 (@RankCircuits.Cash.Proof.aj ℝ q5 q6614 q6150)
   let q6616 := RankCircuits.Cash.Proof.node q6614 q6150
   have q6617 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6615 (@RankCircuits.Cash.Proof.aj ℝ q5 q6097 q6616)
   have q6618 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5792 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q6619 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6617 q6618 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let q6620 := RankCircuits.Cash.Proof.node q6097 q6616
   have q6621 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6619 (@RankCircuits.Cash.Proof.aj ℝ q5 q6071 q6620)
   let q6622 := RankCircuits.Cash.Proof.node q6071 q6620
   have q6623 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6621 (@RankCircuits.Cash.Proof.aj ℝ q5 q6622 q6252)
   have q6624 := @RankCircuits.Cash.Proof.aj ℝ q5 q6536 (RankCircuits.Cash.Proof.node q6622 q6252)
   have q6625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6611 q6623 q6624
   have q6626 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5750 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
   have q6627 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2671 (⟨0, 159999999999984, 0⟩) (⟨159999999999984, 0, 0⟩) rfl
   have q6628 := @RankCircuits.Cash.Proof.both ℝ _ q5759 q5673 q6335 q6344 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6626 q6627 q134
   have q6629 := @RankCircuits.Cash.Proof.right1 ℝ _ q6313 q6347 (RankCircuits.Cash.Proof.node q5759 q5673) RankCircuits.Cash.Proof.z q6313 q6628 (@RankCircuits.Cash.Proof.azr ℝ q5 q6313)
   have q6630 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q6629 (@RankCircuits.Cash.Proof.aj ℝ q5 q6356 q6313)
   have q6631 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q6356 q6313) q6547
   have q6632 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q6630 q6631
   have q6633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6625 q6632 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6609 q6633 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6579 q6634 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q6637 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q749 (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
   have q6638 := @RankCircuits.Cash.Proof.both ℝ _ q4620 q4606 q6235 q6133 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6637 q6132 q134
   have q6639 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨24022651003668807561612837879, 0, 2499⟩) (⟨0, 24022651003668807561612837879, 2499⟩) rfl
   have q6640 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6641 := @RankCircuits.Cash.Proof.both ℝ _ q736 q4378 q3937 q6099 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4167 q6640 q134
   have q6642 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨24022651003668807561612837879, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q4568 (RankCircuits.Cash.Proof.leaf
     ⟨0, 24022651003668807561612837879, 2499⟩ RankCircuits.Cash.Proof.eps) q6491 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6639 q6641 q134
   have q6643 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6642 q6638 q134
   have q6644 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4638 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have q6645 := @RankCircuits.Cash.Proof.both ℝ _ q5085 q4674 q6496 q5786 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6643 q6644 q134
   have q6646 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q806 (⟨319999999999968, 0, 0⟩) (⟨0, 319999999999968, 0⟩) rfl
   have q6647 := @RankCircuits.Cash.Proof.both ℝ _ q798 q4706 q3000 q5890 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4170 q6646 q134
   have q6648 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q822 (⟨159999999999984, 0, 0⟩) (⟨0, 159999999999984, 0⟩) rfl
   have q6649 := @RankCircuits.Cash.Proof.both ℝ _ q4709 q4714 q5898 q6340 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6647 q6648 q134
   have q6650 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q174 (⟨479999999999952, 0, 0⟩) (⟨0, 479999999999952, 0⟩) rfl
   have q6651 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨1279999999999872, 0, 0⟩) (⟨0, 1279999999999872, 0⟩) rfl
   have q6652 := @RankCircuits.Cash.Proof.both ℝ _ q5495 q4751 q6554 q5657 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6650 q6651 q134
   have q6653 := @RankCircuits.Cash.Proof.both ℝ _ q4715 q5497 q6556 q6557 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6649 q6652 q134
   have q6654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6645 q6653 q134
   have q6655 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4815 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q6656 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4847 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have q6657 := @RankCircuits.Cash.Proof.both ℝ _ q1206 q4854 q3158 q6442 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1189 q6656 q134
   have q6658 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4873 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q6659 := @RankCircuits.Cash.Proof.both ℝ _ q5089 q4912 q6498 q5647 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6657 q6658 q134
   have q6660 := @RankCircuits.Cash.Proof.both ℝ _ q4831 (RankCircuits.Cash.Proof.node q5089 q4912) q5603 q6562 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6655 q6659 q134
   have q6661 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1395 (⟨8000000000, 0, 0⟩) (⟨0, 8000000000, 0⟩) rfl
   have q6662 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1543 (⟨327680000, 0, 0⟩) (⟨0, 327680000, 0⟩) rfl
   have q6663 := @RankCircuits.Cash.Proof.both ℝ _ q1474 q5019 q3159 q6249 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q4184 q6662 q134
   have q6664 := @RankCircuits.Cash.Proof.both ℝ _ q4999 (RankCircuits.Cash.Proof.node q1474 q5019) q6047 q6290 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6661 q6663 q134
   have q6665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6660 q6664 q134
   have q6666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6654 q6665 q134
   have q6667 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1674 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
   have q6668 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1730 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
   have q6669 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q233 (⟨9999999999999, 0, 0⟩) (⟨0, 9999999999999, 0⟩) rfl
   have q6670 := @RankCircuits.Cash.Proof.both ℝ _ q5172 q5177 q5699 q6407 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6668 q6669 q134
   have q6671 := @RankCircuits.Cash.Proof.both ℝ _ q5163 q5180 q6081 q6568 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6667 q6670 q134
   have q6672 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1924 (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
   have q6673 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q5163 q5180) q5224 q6570 q6161 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6671 q6672 q134
   have q6674 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2129 (⟨81920000, 0, 0⟩) (⟨0, 81920000, 0⟩) rfl
   have q6675 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2150 (⟨128000000000, 0, 0⟩) (⟨0, 128000000000, 0⟩) rfl
   have q6676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6674 q6675 q134
   have q6677 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2171 (⟨1024000000000, 0, 0⟩) (⟨0, 1024000000000, 0⟩) rfl
   have q6678 := @RankCircuits.Cash.Proof.both ℝ _ q5320 q5326 q5716 q6315 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6676 q6677 q134
   have q6679 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1104 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
   have q6680 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2357 (⟨39999999999996, 0, 0⟩) (⟨0, 39999999999996, 0⟩) rfl
   have q6681 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2405 (⟨4096000000000, 0, 0⟩) (⟨0, 4096000000000, 0⟩) rfl
   have q6682 := @RankCircuits.Cash.Proof.both ℝ _ q5401 q5405 q5956 q6149 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6680 q6681 q134
   have q6683 := @RankCircuits.Cash.Proof.both ℝ _ q5356 q5408 q5944 q6572 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6679 q6682 q134
   have q6684 := @RankCircuits.Cash.Proof.both ℝ _ q5327 (RankCircuits.Cash.Proof.node q5356 q5408) q6574 q6575 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6678 q6683 q134
   have q6685 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6673 q6684 q134
   have q6686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6666 q6685 q134
   have q6687 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q850 (⟨0, 639999999999936, 0⟩) (⟨639999999999936, 0, 0⟩) rfl
   have q6688 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1277 (⟨0, 79999999999992, 0⟩) (⟨79999999999992, 0, 0⟩) rfl
   have q6689 := @RankCircuits.Cash.Proof.both ℝ _ q4732 q4929 q5658 q5670 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6687 q6688 q134
   have q6690 := @RankCircuits.Cash.Proof.both ℝ _ q5126 q1191 q6585 q2775 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6689 q1194 q134
   have q6691 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4641 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
   have q6692 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1921 (⟨0, 2000000000, 0⟩) (⟨2000000000, 0, 0⟩) rfl
   have q6693 := @RankCircuits.Cash.Proof.both ℝ _ q4671 q5225 q5758 q5763 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6691 q6692 q134
   have q6694 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5235 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q6695 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4681 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q6696 := @RankCircuits.Cash.Proof.both ℝ _ q5252 q4692 q5787 q5820 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6694 q6695 q134
   have q6697 := @RankCircuits.Cash.Proof.both ℝ _ q5537 q1475 q5825 q3001 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6696 q4230 q134
   have q6698 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q819 (⟨0, 319999999999968, 0⟩) (⟨319999999999968, 0, 0⟩) rfl
   have q6699 := @RankCircuits.Cash.Proof.right1 ℝ _ q5840 q5893 q4719 RankCircuits.Cash.Proof.z q5840 q6698 (@RankCircuits.Cash.Proof.azr ℝ q5 q5840)
   have q6700 := @RankCircuits.Cash.Proof.both ℝ _ q5539 q4719 q5832 q6594 RankCircuits.Cash.Proof.z q5840 q5840 q6697 q6699 (@RankCircuits.Cash.Proof.azl ℝ q5 q5840)
   have q6701 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1106 (⟨2432, 0, 0⟩) (⟨0, 2432, 0⟩) rfl
   have q6702 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1741 (⟨0, 19999999999998, 0⟩) (⟨19999999999998, 0, 0⟩) rfl
   have q6703 := @RankCircuits.Cash.Proof.both ℝ _ q5542 q5178 q6600 q5957 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6701 q6702 q134
   have q6704 := @RankCircuits.Cash.Proof.both ℝ _ q5544 q5545 q6602 q6603 q5840 RankCircuits.Cash.Proof.z q5840 q6700 q6703 (@RankCircuits.Cash.Proof.azr ℝ q5 q5840)
   have q6705 := @RankCircuits.Cash.Proof.both ℝ _ q5547 q5548 (RankCircuits.Cash.Proof.node q5758 q5763) (RankCircuits.Cash.Proof.node q6602 q6603) RankCircuits.Cash.Proof.z q5840 q5840 q6693 q6704 (@RankCircuits.Cash.Proof.azl ℝ q5 q5840)
   have q6706 := @RankCircuits.Cash.Proof.both ℝ _ q5128 (RankCircuits.Cash.Proof.node q5547 q5548) (RankCircuits.Cash.Proof.node q6585 q2775) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q5758 q5763)
     (RankCircuits.Cash.Proof.node q6602 q6603)) RankCircuits.Cash.Proof.z q5840 q5840 q6690 q6705 (@RankCircuits.Cash.Proof.azl ℝ q5 q5840)
   have q6707 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q635 (⟨0, 16000000000, 0⟩) (⟨16000000000, 0, 0⟩) rfl
   have q6708 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q978 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
   have q6709 := @RankCircuits.Cash.Proof.both ℝ _ q4358 q4837 q6063 q6069 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6707 q6708 q134
   have q6710 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q980 (⟨0, 672000000, 0⟩) (⟨672000000, 0, 0⟩) rfl
   have q6711 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2168 (⟨0, 2048000000000, 0⟩) (⟨2048000000000, 0, 0⟩) rfl
   have q6712 := @RankCircuits.Cash.Proof.both ℝ _ q5553 q5331 q6614 q6150 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6710 q6711 q134
   have q6713 := @RankCircuits.Cash.Proof.right1 ℝ _ q6097 q6616 q5555 RankCircuits.Cash.Proof.z q6097 q6712 (@RankCircuits.Cash.Proof.azr ℝ q5 q6097)
   have q6714 := @RankCircuits.Cash.Proof.both ℝ _ q5131 q5555 q6071 q6620 RankCircuits.Cash.Proof.z q6097 q6097 q6709 q6713 (@RankCircuits.Cash.Proof.azl ℝ q5 q6097)
   have q6715 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2259 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
   have q6716 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1503 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
   have q6717 := @RankCircuits.Cash.Proof.both ℝ _ q5373 q5011 q6231 q6236 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6715 q6716 q134
   have q6718 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2005 (⟨0, 327680000, 0⟩) (⟨327680000, 0, 0⟩) rfl
   have q6719 := @RankCircuits.Cash.Proof.both ℝ _ q5557 q5258 q6238 q6247 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6717 q6718 q134
   have q6720 := @RankCircuits.Cash.Proof.both ℝ _ q5559 q5560 q6622 q6252 q6097 RankCircuits.Cash.Proof.z q6097 q6714 q6719 (@RankCircuits.Cash.Proof.azr ℝ q5 q6097)
   have q6721 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 13862943599998613605640000, 0⟩) (⟨13862943599998613605640000, 0, 0⟩) rfl
   have q6722 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q608 q6721 q134
   have q6723 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6722 q6720 (@RankCircuits.Cash.Proof.azl ℝ q5 q6097)
   have q6724 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1827 (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
   have q6725 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q2210 (⟨0, 1024000000000, 0⟩) (⟨1024000000000, 0, 0⟩) rfl
   have q6726 := @RankCircuits.Cash.Proof.both ℝ _ q5218 q5341 q6356 q6313 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6724 q6725 q134
   have q6727 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q152 (⟨0, 4999999999999500, 0⟩) (⟨4999999999999500, 0, 0⟩) rfl
   have q6728 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q4983 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q6729 := @RankCircuits.Cash.Proof.both ℝ _ q4737 q4993 q6395 q6387 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6727 q6728 q134
   have q6730 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q231 (⟨0, 8976000000000, 0⟩) (⟨8976000000000, 0, 0⟩) rfl
   have q6731 := @RankCircuits.Cash.Proof.both ℝ _ q5138 q5565 q6397 q6542 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6729 q6730 q134
   have q6732 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q5149 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q6733 := @RankCircuits.Cash.Proof.both ℝ _ q5158 q1566 q6440 q3968 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6732 q4271 q134
   have q6734 := @RankCircuits.Cash.Proof.both ℝ _ q5567 q5568 q6545 q6449 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6731 q6733 q134
   have q6735 := @RankCircuits.Cash.Proof.both ℝ _ q5484 (RankCircuits.Cash.Proof.node q5567 q5568)
     (RankCircuits.Cash.Proof.node q6356 q6313) q6547 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q6726 q6734 q134
   have q6736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6723 q6735 (@RankCircuits.Cash.Proof.azr ℝ q5 q6097)
   have q6737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6706 q6736 (@RankCircuits.Cash.Proof.aj ℝ q5 q5840 q6097)
   have q6738 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6686 q6737 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q6740 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6741 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q6742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6740 q6741 q134
   have q6744 := fun (q1 : (¬capacity r q2 ≤ q3 ^ 80000 * Nat.cast (I r) :)) => have q571 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q570 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q583 := (fun
     (q250 : RankCircuits.Cash.L.D q252 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q253 q572 q574 q579 _ _ 1 _ q250 (RankCircuits.Cash.L.refute _ _ q546) (RankCircuits.Cash.L.packD _ _ q571)
     (@RankCircuits.Cash.L.topD ℝ q5 q581) (@Eq.refl Bool true) :); have q614 := (fun (q243 : RankCircuits.Cash.L.D q248 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q253 q602 q606 _ _ 5 7 q243
     (RankCircuits.Cash.L.refute _ _ q583) (RankCircuits.Cash.L.packD _ _ q599) q612 (@Eq.refl Bool true) :); have q3005 := (fun (q3003 : RankCircuits.Cash.L.D q581 6) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q253 q572 q574 q579 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q5 q252) (RankCircuits.Cash.L.refute _ _ q546) (RankCircuits.Cash.L.packD _ _ q571) q3003 rfl :);
     have q3006 := (@RankCircuits.Cash.L.unpackD ℝ q5 q581 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q3005) :); have q3031 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q3006
     (RankCircuits.Cash.Proof.heqMul _ _ _ q3021 q3030) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q3028 q581 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q578 q580 q3028 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q578 q3028)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q580)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q3032 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2997 q3002) q3031
     (@RankCircuits.Cash.Proof.both ℝ _ q3000 q3001 _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q3025 q3026 q3000 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3000 q3025) (@RankCircuits.Cash.Proof.aj ℝ _ _ q3026))
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q580 q3001 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q3001 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q580)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q3086 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q3032 q3085 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q580 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q580)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q3107 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2983 q3086 q3106 :);
     have q3131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q2925 q3107 q3130 :); have q3411 := (fun (q3409 : RankCircuits.Cash.L.D q611 1) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q253 q602 q606 _ _ 5 2 (@RankCircuits.Cash.L.topD ℝ q5 q248) (RankCircuits.Cash.L.refute _ _ q583) (RankCircuits.Cash.L.packD _ _ q599)
     (@RankCircuits.Cash.L.negD ℝ _ q611 _ 1 q609 q3409) rfl :); have q3412 := (RankCircuits.Cash.L.negD _ _ _ q609 (RankCircuits.Cash.L.refute _ _ q3411) :); have q3414 := (@RankCircuits.Cash.L.unpackD ℝ q5
     (RankCircuits.Cash.Proof.node q3413 q605) RankCircuits.Cash.Proof.Kind.ge q3412 :); have q3415 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q3408 q3414 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q3413 q605 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q605) (@RankCircuits.Cash.Proof.aj ℝ _ q3413 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q3431 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q3317 q3415 q3430 :);
     have q3630 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q3431 q3602 q3629 :);
     have q3665 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q3257 q3630 q3664 :);
     have q4065 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q3665 q4014 q4064 :);
     have q4164 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q3131 q4065 q4163 :);
     have q4277 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q2638 q4164 q4276 :); have q4278 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q4277 :);
     have q4284 := (RankCircuits.Cash.L.negD _ _ 2 q4283 (RankCircuits.Cash.L.negD _ _ 1 q4281 q4278) :); have q4288 := (fun (q240 : RankCircuits.Cash.L.D q242 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q2836
     (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q247) q4285 _ _ _ 1 (RankCircuits.Cash.L.refute _ _ q614) q4286 q240 q4284 (@Eq.refl Bool true) :); have q4290 := (fun (q20 : RankCircuits.Cash.L.D q14 6) =>
     RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q239) q20 (RankCircuits.Cash.L.refute _ _ q4288) rfl :); have q4353 := (fun (q4 : RankCircuits.Cash.L.D q17 2) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q18 q19 (@RankCircuits.Cash.Proof.left1 ℝ _ q7 _ q14 _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7))
     (@RankCircuits.Cash.Proof.left1 ℝ _ q9 q16 _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q5 q7) (RankCircuits.Cash.L.refute _ _ q4290)
     (RankCircuits.Cash.L.packD _ _ q4351) q4 rfl :); have q4354 := (@RankCircuits.Cash.L.unpackD ℝ q5 q17 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q4353) :);
     have q4503 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q4485 q3630 q4502 :);
     have q4523 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q4503 q4014 q4522 :);
     have q4537 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q3131 q4523 q4536 :);
     have q4552 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q4464 q4537 q4551 :); have q4553 := (RankCircuits.Cash.L.packD _ RankCircuits.Cash.Proof.Kind.gt q4552 :);
     have q4566 := (fun (q4376 : RankCircuits.Cash.L.D q4379 6) => RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q247 q242) q249 q2836 q4380 q4382 q4556 q4558 q4560 q4398 _ _ _ 2 _ 7
     (RankCircuits.Cash.L.refute _ _ q614) q4286 (@RankCircuits.Cash.L.topD ℝ q5 q242) (RankCircuits.Cash.L.negD _ _ 1 q4554 q4553) q4376 (RankCircuits.Cash.L.negD _ _ _ q4563 q4564) (@Eq.refl Bool true) :);
     have q4567 := (@RankCircuits.Cash.L.unpackD ℝ q5 q4379 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q4566) :); have q4575 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ q733 q738) q4567 q4574 :); have q4591 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q4375 q4575 q4590 :);
     have q4635 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4591 q4627 q4634 :);
     have q4703 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4635 q4694 q4702 :);
     have q4810 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4703 q4791 q4809 :);
     have q5147 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q4810 q5071 q5146 :);
     have q5575 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q5147 q5493 q5574 :); have q5896 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q3006
     (RankCircuits.Cash.Proof.heqMul _ _ _ q3021 q5895) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q5893 q581 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q578 q580 q5893 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q578 q5893)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q580)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q5897 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q5886 q5896 (@RankCircuits.Cash.Proof.both ℝ _ q534 _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q534 _) (@RankCircuits.Cash.Proof.both ℝ _ q5840 q5843 _ q580 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q5840 _) (@RankCircuits.Cash.Proof.aj ℝ _ q5843 q580) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q5914 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q5838 q5897 q5913 :);
     have q5983 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q5914 q5964 q5982 :);
     have q5994 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q5770 q5983 q5993 :);
     have q6037 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q5748 q5994 q6036 :); have q6091 := (@RankCircuits.Cash.L.weaken ℝ _ q242 1 3 rfl
     (RankCircuits.Cash.L.refute _ _ q4288) :); have q6093 := (fun (q6088 : RankCircuits.Cash.L.D q6089 3) => RankCircuits.Cash.L.orClash _ _ _ _ q6090 q6091 q6088 :);
     have q6094 := (@RankCircuits.Cash.L.unpackD ℝ q5 q6089 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q6093) :); have q6130 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q6094 q6101)
     (RankCircuits.Cash.Proof.heqMul _ _ _ q6114 q6123) q6129 :); have q6178 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q6130 q6168 q6177 :);
     have q6194 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q6190 q6193) q3414 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q3413 q605 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q3413)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q605) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q6210 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q6178 q6194 q6209 :);
     have q6227 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q6087 q6210 q6226 :);
     have q6286 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q6227 q6258 q6285 :);
     have q6309 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q6060 q6286 q6308 :);
     have q6552 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q6309 q6490 q6551 :);
     have q6636 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q6037 q6552 q6635 :);
     have q6739 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q5575 q6636 q6738 :);
     have q6743 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q4354 q6739 q6742 :); (RankCircuits.Cash.Proof.hfalse q6743 :)
   exact Classical.byContradiction q6744)

end Rise
end OAI.NumberTheory.EllipticRank.Geo
