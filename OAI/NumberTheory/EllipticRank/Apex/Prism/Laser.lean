-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Trace

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Spot

def tagMap {X Y : Type} (f : X → Y) (x : Spot ι X) : Spot ι Y :=
  ⟨x.D, f x.tag, x.s, x.t⟩

lemma Good.tagMap {X Y : Type} {x : Spot ι X} (f : X → Y) (h : x.Good) :
    (x.tagMap f).Good := ⟨h.compact,h.cell,h.cs,h.ct⟩

end Spot

namespace Prism
open Laser
variable (P : Prism A)

/-- Clone each facet for every bin. -/
def fleet : Fleet where
  I := P.T.Bin × P.K
  finite := Fintype.ofFinite _
  c k := (P.F k.2).c

/-- Spot of a slot in original coordinates. -/
def bulb (s : P.fleet.Slot) : Spot ι P.G.Port :=
  Sum.elim
    (fun x => ((P.F s.1.2).x x.1 x.2).tagMap Sum.inl)
    (fun y => ((P.F s.1.2).y y.1 y.2).tagMap Sum.inr)
    s.2

def screen (j : P.fleet.Entry) := (P.F j.1.2).z j.2.1 j.2.2

def weight (s : P.fleet.Slot) : ℝ :=
  Sum.elim (fun _ => P.T.w) (fun _ => 1) s.2

def D (s : P.fleet.Slot) := zone s.1.1 (P.bulb s)
def Z (j : P.fleet.Entry) := zone j.1.1 (P.screen j)

def slot_score (s : P.fleet.Slot) :=
  score s.1.1 (P.weight s) (P.F s.1.2).χ (P.bulb s)

def out_score (j : P.fleet.Entry) :=
  score j.1.1 (P.T.w + 1) (P.F j.1.2).χ (P.screen j)

/-- Probe threshold, scaling with bin factor; rates scale inversely. -/
def h (k : P.fleet.I) := P.T.c k.1 * (1-2*P.T.q) * beat

def rate (s : P.fleet.Slot) := (P.F s.1.2).r s.2 / P.T.c s.1.1

namespace Valid

variable {P} {r : ℝ} (g : P.Valid r)
include g

lemma bulb_good (s) : (P.bulb s).Good := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).toGood.tagMap _
  · exact ((g.facet k.2).gy ..).toGood.tagMap _

lemma bulb_money (s) : (P.bulb s).Offers ((P.F s.1.2).r s.2) := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).money
  · exact ((g.facet k.2).gy ..).money

lemma gz (j) : Facet.GoodZ P.G P.T (P.screen j) :=
  (g.facet j.1.2).gz j.2.1 j.2.2

lemma cover (s) (p) (hp : p ∈ closure (P.D s)) :
    ∃ i, (P.bulb s).tag = P.G.mark i ∧
      mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (P.T.minima i) (2*P.T.minima i) := by
  have hx : u s.1.1 p ∈ (P.bulb s).D := home _ (g.bulb_good s) hp
  rw [← c_u s.1.1 p, ← fst_u s.1.1 p]
  rcases s with ⟨k,x|y⟩
  · have f := (g.facet k.2).gx x.1 x.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    refine ⟨.inl i, congrArg Sum.inl e.symm, Sector.smul (P.T.c_pos _).le v,?_⟩
    simpa [Tint.minima] using g.tint.in_x k.1 (f.shell _ hx)
  · have f := (g.facet k.2).gy y.1 y.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    exact ⟨.inr i, congrArg Sum.inr e.symm, Sector.smul (P.T.c_pos _).le v,
      g.tint.in_y k.1 (f.shell _ hx)⟩

lemma z_ext (j) (p) (hp : p ∈ closure (P.Z j)) :
    p.fst ∈ Ioo (1+10*P.T.q) (2-10*P.T.q) := by
  rw [← fst_u j.1.1 p]
  exact g.tint.middle _ ((g.gz j).shell _ (home _ (g.gz j).toGood hp))

variable (a)

/-- Stencil on binned facets. Windows scaled and taken open. -/
def stencil : Stencil (frame a) P.fleet P.G.Port where
  D := P.D
  Z := P.Z
  slot s := by
    refine ⟨zone_cell _ (g.bulb_good s),⟨P.T.δ,2,g.tint.δ_pos,
      by (set_option backward.isDefEq.respectTransparency false in
          rename_i qi1
          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
          have q5 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
          have q6 := @Cash.Proof.normPowOne _ q3 _ _ (@Cash.Proof.normNat ℝ q3 10)
          have q7 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q8 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q9 := @Cash.Proof.powSucc _ q3 _ _ _ _ _ (@Cash.Proof.powDouble _ q3 _ _ _ _ q6 q7) (@Cash.Proof.normNat ℝ q3 10) q8
          have q10 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q11 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q12 := @Cash.Proof.invConst _ q3 _ _ _ (@Cash.Proof.powDouble _ q3 _ _ _ _ q9 q10) q11
          have q13 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q14 := @Cash.Proof.normMul _ q3 _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q12 q13
          let q15 := Cash.Proof.pre P.T.q (nat_lit 1) Cash.Proof.eps
          have q16 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q17 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.q) q16
          have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
          have q19 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q5 q14) q17 q18
          have q20 := And.right (And.right (And.right (Tint.Good.tiny (tint g))))
          have q21 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q19 (And.right q20)
          have q22 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1999999, 0, 999999⟩) (⟨1999999, 0, 999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
          have q23 := @Cash.Proof.hmul _ q3 _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1999999, 0, 999999⟩) rfl) q22
          let q24 := Cash.Proof.pre P.T.δ (nat_lit 1) Cash.Proof.eps
          have q25 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q26 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.δ) q25
          let q27 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
          have q28 := @Cash.Proof.aj ℝ q3 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
          have q29 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.q) q26 q28
          have q30 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q29 (And.left q20)
          have q31 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1999999, 0, 999999⟩ Cash.Proof.eps) q27
          have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1999999, 0, 999999⟩ Cash.Proof.eps) q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
          have q33 := @Cash.Proof.hadd _ q3 Cash.Proof.Kind.gt _ _ _ _ q23 q30 (@Cash.Proof.right0 _ q3 _ _ _ _ _ q31 q32)
          have q34 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
          have q35 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normNat ℝ q3 2) q34
          have q36 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
          have q37 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.δ) q35 q36
          have q39 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q40 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1999999, 0, 999999⟩) (⟨0, 2, 0⟩) (⟨0, 1, 999999⟩) rfl
          have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) q27
          have q42 := @Cash.Proof.left0 ℝ q3 (Cash.Proof.leaf ⟨1999999, 0, 999999⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
            ⟨0, 1, 999999⟩ Cash.Proof.eps) q27) q40 q41
          have q43 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 999999⟩ Cash.Proof.eps) q27)
          have q45 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
          have q46 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q47 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
          have q49 := fun (q1 : ¬P.T.δ < 2) => have q38 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q37 (Cash.Proof.negLT _ _ _ q1) :); have q44 := (@Cash.Proof.hadd _ q3 Cash.Proof.Kind.gt _ _ _ _ q33 q38
            (@Cash.Proof.both _ q3 _ _ _ _ _ _ _ q42 q39 q43) :); have q48 := (@Cash.Proof.hadd _ q3 _ Cash.Proof.Kind.gt _ _ _ q21 q44 q47 :); (@Cash.Proof.hfalse _ q3 q48 :)
          exact Classical.byContradiction q49)⟩,fun p hp => ?_⟩
    obtain ⟨i,_,_,w⟩ := g.cover s p (subset_closure hp)
    change p.fst ∈ Ioo P.T.δ 2
    rw [mem_Ioo]
    cases i
    · change _ ∈ Ioo (1:ℝ) (2*1) at w
      exact ⟨lt_trans (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _ _ _
                           have q2 := And.right (And.right (And.right (Tint.Good.tiny (tint g))))
                           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let q4 := Cash.Proof.pre P.T.δ (nat_lit 1) Cash.Proof.eps
                           have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q6 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.δ) q5
                           let q7 := Cash.Proof.pre P.T.q (nat_lit 1) Cash.Proof.eps
                           have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                           have q9 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.q) q6 q8
                           have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 (And.left q2)
                           have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           have q12 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                           have q13 := @Cash.Proof.normPowOne _ q3 _ _ (@Cash.Proof.normNat ℝ q3 10)
                           have q14 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q15 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q16 := @Cash.Proof.powSucc _ q3 _ _ _ _ _ (@Cash.Proof.powDouble _ q3 _ _ _ _ q13 q14) (@Cash.Proof.normNat ℝ q3 10) q15
                           have q17 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q18 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q19 := @Cash.Proof.invConst _ q3 _ _ _ (@Cash.Proof.powDouble _ q3 _ _ _ _ q16 q17) q18
                           have q20 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q21 := @Cash.Proof.normMul _ q3 _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q19 q20
                           have q22 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q23 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.q) q22
                           let q24 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
                           have q25 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) q24
                           have q26 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q12 q21) q23 q25
                           have q27 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q26 (And.right q2)
                           have q28 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q29 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                           have q30 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q7)
                           have q31 := @Cash.Proof.hmul _ q3 _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q3 _ _ _ _ _ _ q28 q29 q30)
                           let q32 := Cash.Proof.pre P.T.h (nat_lit 1) Cash.Proof.eps
                           have q33 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q34 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.h) q33
                           have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                           have q36 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.q) q34 q35
                           have q37 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q36 (And.left (And.right (Tint.Good.tiny (tint g))))
                           have q38 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                           have q39 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨0, 1, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                           have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨999999, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 999999, 0⟩ q32)
                           have q41 := @Cash.Proof.hmul _ q3 _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q3 (⟨999999, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q3 _ _ _ _ _ _ q38 q39 q40)
                           have q42 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q43 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q24
                           let q44 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q24
                           have q45 := @Cash.Proof.left1 ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q7) (Cash.Proof.leaf ⟨999999, 0, 0⟩ q7) q24 q44 q42 q43
                           have q46 := @Cash.Proof.aj ℝ q3 q44 (Cash.Proof.leaf ⟨0, 999999, 0⟩ q32)
                           have q47 := @Cash.Proof.hadd _ q3 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q31 q41 (@Cash.Proof.right0 _ q3 _ _ _ _ _ q45 q46)
                           have q48 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q49 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                           have q50 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.h) q48 q49
                           have q51 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q50 (And.left (Tint.Good.tiny (tint g)))
                           have q52 := @Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                           have q53 := @Cash.Proof.hmul _ q3 _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q3 (⟨999999, 0, 0⟩) rfl) q52
                           have q54 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨0, 999999, 0⟩) (⟨999999, 0, 0⟩) rfl
                           have q55 := @Cash.Proof.left1 ℝ q3 q44 (Cash.Proof.leaf ⟨0, 999999, 0⟩ q32) (Cash.Proof.leaf ⟨999999, 0, 0⟩ q32) Cash.Proof.z q44 q54 (@Cash.Proof.azr ℝ q3 q44)
                           have q56 := @Cash.Proof.hadd _ q3 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q47 q53 q55
                           have q57 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q58 := @Cash.Proof.normNeg _ q3 _ _ _ (@Cash.Proof.normOne ℝ q3) q57
                           have q59 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q60 := @Cash.Proof.normSub _ q3 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 P.T.δ) q58 q59
                           have q62 := @Cash.Proof.left0 ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q24 q57 (@Cash.Proof.azl ℝ q3 q24)
                           have q63 := @Cash.Proof.aj ℝ q3 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                           have q65 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q66 := @Cash.Proof.both _ q3 _ _ _ _ _ _ _ q22 q65 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q68 := fun (q1 : ¬P.T.δ < 1) => have q61 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q60 (Cash.Proof.negLT _ _ _ q1) :); have q64 := (@Cash.Proof.hadd _ q3 Cash.Proof.Kind.gt _ _ _ _ q56 q61
                             (@Cash.Proof.right0 _ q3 _ _ _ _ _ q62 q63) :); have q67 := (@Cash.Proof.hadd _ q3 _ Cash.Proof.Kind.gt _ _ _ q10 q64 q66 :); (@Cash.Proof.hfalse _ q3 q67 :)
                           exact Classical.byContradiction q68)) w.1, w.2.trans_le (by norm_num)⟩
    · change _ ∈ Ioo P.T.δ (2*P.T.δ) at w
      exact ⟨w.1, lt_trans w.2 (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 _ _ _
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q3 := And.right (And.right (And.right (Tint.Good.tiny (tint g))))
                                    let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q5 := Cash.Proof.pre P.T.δ (nat_lit 1) Cash.Proof.eps
                                    have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q7 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.δ) q6
                                    let q8 := Cash.Proof.pre P.T.q (nat_lit 1) Cash.Proof.eps
                                    have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                    have q10 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.q) q7 q9
                                    have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 (And.left q3)
                                    have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q13 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                    have q14 := @Cash.Proof.normPowOne _ q4 _ _ (@Cash.Proof.normNat ℝ q4 10)
                                    have q15 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q16 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q17 := @Cash.Proof.powSucc _ q4 _ _ _ _ _ (@Cash.Proof.powDouble _ q4 _ _ _ _ q14 q15) (@Cash.Proof.normNat ℝ q4 10) q16
                                    have q18 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q19 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q20 := @Cash.Proof.invConst _ q4 _ _ _ (@Cash.Proof.powDouble _ q4 _ _ _ _ q17 q18) q19
                                    have q21 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q22 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q20 q21
                                    have q23 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q24 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.q) q23
                                    let q25 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
                                    have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 999999⟩ Cash.Proof.eps) q25
                                    have q27 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (Eq.trans q13 q22) q24 q26
                                    have q28 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q27 (And.right q3)
                                    have q29 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q30 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                    have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q8)
                                    have q32 := @Cash.Proof.hmul _ q4 _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q4 _ _ _ _ _ _ q29 q30 q31)
                                    let q33 := Cash.Proof.pre P.T.h (nat_lit 1) Cash.Proof.eps
                                    have q34 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q35 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.h) q34
                                    have q36 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                    have q37 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.q) q35 q36
                                    have q38 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q37 (And.left (And.right (Tint.Good.tiny (tint g))))
                                    have q39 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                    have q40 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
                                    have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨999999, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 999999, 0⟩ q33)
                                    have q42 := @Cash.Proof.hmul _ q4 _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q4 (⟨999999, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q4 _ _ _ _ _ _ q39 q40 q41)
                                    have q43 := @Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q44 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25
                                    let q45 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q25
                                    have q46 := @Cash.Proof.left1 ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q8) (Cash.Proof.leaf ⟨999999, 0, 0⟩ q8) q25 q45 q43 q44
                                    have q47 := @Cash.Proof.aj ℝ q4 q45 (Cash.Proof.leaf ⟨0, 999999, 0⟩ q33)
                                    have q48 := @Cash.Proof.hadd _ q4 Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q32 q42 (@Cash.Proof.right0 _ q4 _ _ _ _ _ q46 q47)
                                    have q49 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q50 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                                    have q51 := @Cash.Proof.normSub _ q4 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 P.T.h) q49 q50
                                    have q52 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q51 (And.left (Tint.Good.tiny (tint g)))
                                    have q53 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
                                    have q54 := @Cash.Proof.hmul _ q4 _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q4 (⟨999999, 0, 0⟩) rfl) q53
                                    have q55 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 999999, 0⟩) (⟨999999, 0, 0⟩) rfl
                                    have q56 := @Cash.Proof.left1 ℝ q4 q45 (Cash.Proof.leaf ⟨0, 999999, 0⟩ q33) (Cash.Proof.leaf ⟨999999, 0, 0⟩ q33) Cash.Proof.z q45 q55 (@Cash.Proof.azr ℝ q4 q45)
                                    have q57 := @Cash.Proof.hadd _ q4 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q48 q54 q56
                                    have q58 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q59 := @Cash.Proof.normNeg _ q4 _ _ _ (@Cash.Proof.normNat ℝ q4 2) q58
                                    have q60 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                    have q61 := @Cash.Proof.normMul _ q4 _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 P.T.δ) q60
                                    have q62 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                    have q64 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                    have q65 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                    have q66 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                    have q68 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q69 := @Cash.Proof.left0 ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q25 q68 (@Cash.Proof.azl ℝ q4 q25)
                                    have q70 := @Cash.Proof.aj ℝ q4 q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                    have q72 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q73 := @Cash.Proof.both _ q4 _ _ _ _ _ _ _ q23 q72 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                    have q75 := fun (q1 : ¬2 * P.T.δ < 2) => have q63 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q4 _ _ _ _ _ q61 q59 q62) (Cash.Proof.negLT _ _ _ q1) :);
                                      have q67 := (@Cash.Proof.hmul _ q4 _ _ _ _ _ q63 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ q4 _ _ _ _ _ _ q64 q65 q66) :);
                                      have q71 := (@Cash.Proof.hadd _ q4 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q57 q67 (@Cash.Proof.right0 _ q4 _ _ _ _ _ q69 q70) :);
                                      have q74 := (@Cash.Proof.hadd _ q4 _ Cash.Proof.Kind.gt _ _ _ q11 q71 q73 :); (@Cash.Proof.hfalse _ q4 q74 :)
                                    exact Classical.byContradiction q75))⟩
  out j := by
    refine ⟨zone_cell _ (g.gz j).toGood,⟨1,2,zero_lt_one,by norm_num⟩,fun p hp => ?_⟩
    obtain ⟨x,y⟩ := g.z_ext j p (subset_closure hp)
    change 1 < p.fst ∧ p.fst < 2
    exact ⟨lt_trans (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have q7 := fun (q1 : ¬1 < 1 + 10 * P.T.q) => have q3 : ((1 + 10 * P.T.q) : ℝ) ≤ 1 := ((not_lt.mp q1) :); have q4 : (0 : ℝ) < P.T.h := ((And.left (Tint.Good.tiny (tint g))) :);
                           have q5 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right (Tint.Good.tiny (tint g)))) :); (lt_irrefl _ (by linear_combination q3 + 10 * q4 + 10 * q5 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q7)) x, lt_trans y (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1
                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                 have q8 := fun (q1 : ¬2 - 10 * P.T.q < 2) => have q4 : (2 : ℝ) ≤ (2 - 10 * P.T.q) := ((not_lt.mp q1) :); have q5 : (0 : ℝ) < P.T.h := ((And.left
                                                                                   (Tint.Good.tiny (tint g))) :); have q6 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right (Tint.Good.tiny (tint g)))) :);
                                                                                   (lt_irrefl _ (by linear_combination q4 + 10 * q5 + 10 * q6 : (0 : ℝ) < 0) :)
                                                                                 exact Classical.byContradiction q8))⟩
  tag s := (P.bulb s).tag
  edge j := P.G.parses (P.screen j).tag
  h := P.h
  R := P.rate
  q := P.T.q

end Valid
end Prism
end OAI.NumberTheory.EllipticRank.Apex
