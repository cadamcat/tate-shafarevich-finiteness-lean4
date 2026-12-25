-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Ray

/-!
# Low-pass value
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K] [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry]


namespace Atlas

variable (M : Atlas S) (x y z : Bag S K)

abbrev F (x : Bag S K) := M.V (cold K) 0 x

def germ (x : Bag S K) := ⨅ r : Factor, M.F (x.scale r)

lemma F_diff (r : Factor) :
    ∃ p : (cold K).Rep S 0, M.F (x.scale r) - M.F (y.scale r) ≤
      (cold K).profile p x - (cold K).profile p y := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r) (y.scale r)
  have h : 0 = (0 : ℝ) / r.val := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := 0 / r.val
                                      let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q5 := Eq.trans (@Cash.Rules.div_rule ℝ q4 0 r.val) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mzl ℝ _ _))
                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q7 := Cash.Proof.normSub _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q8 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ q7 q3
                                      have q10 := Cash.Proof.normNeg _ _ _ q5 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q10 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                      have q12 := fun (q9 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q11 q9
                                      have q14 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                      have q15 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q14
                                      have q17 := fun (q13 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q16 := (Cash.Proof.hadd _ _ _ _ _ q13 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q16 :)
                                      have q20 := fun (q1 : ¬0 = q2) => have q18 := (Or.resolve_left (Or.imp q8 q12 (Cash.Proof.neCases _ _ _ q1)) q17 :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q18 (@Cash.Proof.hz ℝ q4)
                                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q19 :)
                                      exact Classical.byContradiction q20)
  rw [Air.zoom_eq _ .base _ _ h,Air.zoom_eq _ .base _ _ h] at hp
  exact ⟨_,hp⟩

lemma germ_le (r) : M.germ x ≤ M.F (x.scale r) := by
  apply ciInf_le _ r
  obtain ⟨b,hb⟩ := Air.bounded x .base
  refine ⟨-b,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨p,hp⟩ := M.F_diff 0 x t
  change M.V _ _ 0 - _ ≤ _ at hp
  rw [M.V_zero .base,map_zero] at hp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Cash.Proof.normAtom ℝ q2 (|DFunLike.coe (Air.profile (cold K) p) x|)
   have q4 := @Cash.Proof.normAtom ℝ q2 (DFunLike.coe (Air.profile (cold K) p) x)
   have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe (Air.profile (cold K) p) x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe (Air.profile (cold K) p) x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q4 q5) q6
   have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |DFunLike.coe (Air.profile (cold K) p) x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe (Air.profile
     (cold K) p) x) 1 Cash.Proof.eps))
   have q9 := @Cash.Rules.abs_rule ℝ q2 (DFunLike.coe (Air.profile (cold K) p) x)
   have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q3 q7 q8) (And.left (And.right (And.right q9)))
   have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q11
   have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (F M (Bag.scale t x)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (F M (Bag.scale t x))) q13
   have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (F M (Bag.scale t x)) 1 Cash.Proof.eps))
   have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |DFunLike.coe (Air.profile (cold K) p) x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |DFunLike.coe (Air.profile (cold K) p) x| 1 Cash.Proof.eps))
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q3 q17) q18
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (hb p)
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q4 q5) (@Cash.Proof.azl ℝ _ _)
   have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (F M (Bag.scale t x)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q14 (@Cash.Proof.azl ℝ _ _)) q22
   have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe (Air.profile (cold K) p) x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (F M (Bag.scale t x)) 1 Cash.Proof.eps))
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q23 q24) hp
   have q26 := Cash.Proof.hadd _ _ _ _ _ q20 q25 (@Cash.Proof.aj ℝ _ _ _)
   have q29 := fun (q1 : ¬-b ≤ F M (Bag.scale t x)) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q14 q15) (Cash.Proof.negLE _ _ _ q1) :);
     have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q16 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q22
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q27 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17 q5 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q28 :)
   exact Classical.byContradiction q29)


lemma germ_diff {b : ℝ} (h : ∀ p : (cold K).Rep S 0,
    (cold K).profile p x - (cold K).profile p y ≤ b) :
    M.germ x - M.germ y ≤ b := by
  rw [sub_le_comm]
  apply le_ciInf
  intro r
  obtain ⟨p,hp⟩ := M.F_diff x y r
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := DFunLike.coe (Air.profile (cold K) p) x
   have q4 := @Cash.Proof.normAtom ℝ q2 (DFunLike.coe (Air.profile (cold K) p) y)
   let q5 := Cash.Proof.pre (DFunLike.coe (Air.profile (cold K) p) y) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (Cash.Proof.normNeg _ _ _ q4 q6) (@Cash.Proof.ajs ℝ q2 q7 q8)
   have q10 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q9 q12) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (h p)
   let q15 := Cash.Proof.pre (F M (Bag.scale r y)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (F M (Bag.scale r y))) q16
   let q18 := Cash.Proof.pre (F M (Bag.scale r x)) 1 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (F M (Bag.scale r x))) q17 (@Cash.Proof.ajs ℝ q2 q19 q20)
   have q22 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.left1 ℝ _ q8 q7 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q7 _ _ (@Cash.Proof.ajs ℝ _ q7 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q8 _))
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 hp
   have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q27
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (germ M x)) q28 (@Cash.Proof.ajs ℝ _ _ _)
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   let q31 := Cash.Proof.pre (germ M x) 1 Cash.Proof.eps
   have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)) q20
   have q35 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (germ M x)) q35
   have q37 := @Cash.Proof.ajs ℝ q2 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (F M (Bag.scale r x))) q36 q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (@germ_le S _ _ qi2 qi3 M x r)
   have q40 := @Cash.Proof.left1 ℝ _ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) Cash.Proof.z q8 q35 (@Cash.Proof.azr ℝ q2 q8)
   have q41 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q2 q30 q8)
   have q42 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) q7 q19 Cash.Proof.z q7 q42 (@Cash.Proof.azl ℝ q2 q7)
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ q2 (Cash.Proof.node q30 q8) q7)
   have q47 := fun (q1 : ¬germ M x - b ≤ F M (Bag.scale r y)) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q29 q17 q32) (Cash.Proof.negLE _ _ _ q1) :);
     have q34 := (Cash.Proof.hadd _ _ _ _ _ q26 q33 (@Cash.Proof.both ℝ _ q8 _ _ q20 _ _ _ (@Cash.Proof.right1 ℝ _ q30 _ q8 _ _ (@Cash.Proof.aj ℝ _ q8 _) (@Cash.Proof.aj ℝ _ q30 _)) (@Cash.Proof.left0 ℝ _ _ _ q20 _ _ q16
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q39 q44 :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q45 (@Cash.Proof.both ℝ _ _ _ _ q7 _ _ _
     (@Cash.Proof.both ℝ _ _ _ q30 q8 _ _ _ q27 q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q46 :)
   exact Classical.byContradiction q47)

lemma F_mono {r r' s s' : Factor} (hr : r ≤ r') (hs : s ≤ s') :
    M.F (x.scale r + y.scale s) ≤ M.F (x.scale r' + y.scale s') := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r + y.scale s) (x.scale r' + y.scale s')
  rw [map_add,map_add] at hp
  exact sub_nonpos.mp (hp.trans (sub_nonpos.mpr (add_le_add
    (ray_mono x hr p) (ray_mono y hs p))))

lemma mixed {I : Type*} {l : Filter I} {r s : I → Factor}
    (hr : Tendsto (fun i => (r i).val) l (𝓝 0))
    (hs : Tendsto (fun i => (s i).val) l (𝓝 0)) :
    Tendsto (fun i => M.F (x.scale (r i) + y.scale (s i))) l (𝓝 (M.germ (x+y))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    apply Eventually.of_forall
    intro i
    have h := M.germ_le (x+y) (min (r i) (s i))
    rw [Bag.scale_add] at h
    exact hb.trans_le (h.trans (M.F_mono x y (min_le_left ..) (min_le_right ..)))
  intro b hb
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hb

  rw [Bag.scale_add] at ht
  filter_upwards [hr.eventually (ge_mem_nhds t.pos),hs.eventually (ge_mem_nhds t.pos)] with i h k
  exact ht.trans_le' (M.F_mono x y h k)

omit [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] in
private lemma drip : Tendsto (fun t : Factor => t.val) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun t => h.trans t.pos, fun b hb => ?_⟩
  exact eventually_lt_atBot (⟨b,hb⟩ : Factor)

lemma germ_scale (r : Factor) : M.germ (x + y.scale r) = M.germ (x + y) := by
  have d : Tendsto (fun t : Factor => (t.prod r).val) atBot (𝓝 0) := by
    simpa using! drip.mul_const r.val
  refine tendsto_nhds_unique (M.mixed _ _ drip drip) ?_
  simpa only [Bag.scale_prod] using M.mixed x y drip d

end Atlas

def Bag.returned (w : Place K) (x : Bag S K) := x.pay (compRate w 1)

abbrev Sky (S : Scene) (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, (warm w).Rep S 1

def report (p : Sky S K) (w : Place K) : Bag S K →+ ℝ :=
  (warm w).profile (p w)

namespace Atlas
variable (M : Atlas S) (x y z : Bag S K)


lemma warm_compare :
    ∃ C, ∀ (w : Place K) (t u : Factor), u.val = t.val*t.val → ∀ z,
      ∃ p : (warm w).Rep S 1,
        M.V (warm w) u.val (x.scale t + y.scale u) -
        (M.F (x.scale t + (Bag.returned w z).scale u) + C*t.val)
        ≤ (warm w).profile p y - (warm w).profile p z := by
  obtain ⟨C,hC⟩ := Air.pay_bound x .base
  refine ⟨C,fun w t u e z => ?_⟩
  have hv := Valid.place w u.pos
  obtain ⟨p,hp⟩ := M.diff hv (x.scale t + y.scale u) (x.scale t + z.scale u)
  have eu : 1 = u.val / u.val := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := u.val
                                     let q3 := q2 / q2
                                     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q6) rfl
                                     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (q2⁻¹)) q7
                                     have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q9
                                     have q11 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q2) q8) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q12 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt 1 q3) => Cash.Proof.certify _ _ _ _ q11 q4
                                     have q14 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q15 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q2) q8) q14
                                     have q16 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))
                                     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q15 q16
                                     have q18 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 1) => Cash.Proof.certify _ _ _ _ q17 q13
                                     let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                     have q22 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q22
                                     have q24 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q23 q24
                                     have q27 := fun (q20 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q20
                                     have q30 := fun (q28 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ q8 q14) q16) q28
                                     have q31 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q34 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q33 q34
                                     have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Factor.pos u)
                                     have q37 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q39 := fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q32 q36 q37)
                                     have q40 := Or.resolve_left (Or.imp q27 q30 (And.right (And.right q31))) q39
                                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                     have q42 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))
                                     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                     have q44 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)))
                                     have q45 := Cash.Proof.heqMul _ _ _ q40 (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q44)
                                     have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                     have q48 := Cash.Proof.heqMul _ _ _ q45 (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q16)
                                     have q50 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1
                                       (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))))) => have q49 := (Cash.Proof.hadd _ _ _ _ _ q19 q48 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q14
                                       (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q49 :)
                                     have q53 := fun (q1 : ¬1 = q3) => have q51 := (Or.resolve_left (Or.imp q12 q18 (Cash.Proof.neCases _ _ _ q1)) q50 :); have q52 := (Cash.Proof.hadd _ _ _ _ _ q51 q45 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q9
                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q52 :)
                                     exact Classical.byContradiction q53)
  rw [map_add,map_add,add_sub_add_left_eq_sub,Air.zoom_eq _ hv p u eu,
    Air.zoom_eq _ hv p u eu] at hp
  refine ⟨_, (sub_le_sub le_rfl ?_).trans hp⟩
  apply (M.upper u.pos _ w).trans
  have hz : compRate w 1 = compRate w u.val / u.val := by
    cases w; exact eu; simp [compRate]
  let d := compRate w u.val / t.val
  rw [Bag.pay_add,Bag.scale_pay x t (rfl : d = _),Bag.scale_pay z u hz]
  let z' := (z.returned w).scale u
  obtain ⟨q,hq⟩ := M.diff .base ((x.pay d).scale t + z') (x.scale t + z')

  have et : 0 = 0 / t.val := by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := 0 / t.val
                                 let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have qq5 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 0 t.val) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mzl ℝ _ _))
                                 have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq7 := Cash.Proof.normSub _ _ _ _ _ qq5 qq6 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq8 := fun (qq3 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 qq2) => Cash.Proof.certify _ _ _ _ qq7 qq3
                                 have qq10 := Cash.Proof.normNeg _ _ _ qq5 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq10 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                 have qq12 := fun (qq9 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 0) => Cash.Proof.certify _ _ _ _ qq11 qq9
                                 have qq14 := @Cash.Proof.mzl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have qq15 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ qq4) qq14
                                 have qq17 := fun (qq13 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have qq16 := (Cash.Proof.hadd _ _ _ _ _ qq13 qq15 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z) :); (Cash.Proof.hfalse qq16 :)
                                 have qq20 := fun (qq1 : ¬0 = qq2) => have qq18 := (Or.resolve_left (Or.imp qq8 qq12 (Cash.Proof.neCases _ _ _ qq1)) qq17 :); have qq19 := (Cash.Proof.hadd _ _ _ _ _ qq18 (@Cash.Proof.hz ℝ qq4)
                                   (@Cash.Proof.azl ℝ qq4 Cash.Proof.z) :); (Cash.Proof.hfalse qq19 :)
                                 exact Classical.byContradiction qq20)
  rw [map_add,map_add,add_sub_add_right_eq_sub,Air.zoom_eq _ .base q t et,
    Air.zoom_eq _ .base q t et] at hq
  refine sub_le_iff_le_add'.mp (hq.trans (sub_le_iff_le_add'.mpr (hC _ d _ t.pos.le ?_)))
  dsimp [d]
  cases w <;> simp only [compRate,id] <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 := t.val
                                              let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let qq5 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                              have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq6
                                              have qq8 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                              have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq7 qq8
                                              have qq11 := fun (qq3 : qq2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq9 qq3
                                              let qq13 := Cash.Proof.pre qq2⁻¹ 1 Cash.Proof.eps
                                              have qq14 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                                              have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                                              have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 (qq2⁻¹)) qq15
                                              have qq17 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 qq13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.aj ℝ _ _ _)
                                              have qq20 := fun (qq12 : qq2 * qq2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq12
                                              have qq21 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq2))
                                              have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                              have qq24 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                                              have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq23 qq24
                                              have qq26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq25 (Factor.pos t)
                                              have qq27 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq29 := fun (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq22 qq26 qq27)
                                              have qq30 := Or.resolve_left (Or.imp qq11 qq20 (And.right (And.right qq21))) qq29
                                              have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq5) rfl
                                              have qq32 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsR ℝ qq4 qq13)
                                              have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq32 rfl
                                              let qq34 := Cash.Proof.pre qq2 2 qq13
                                              let qq35 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq34
                                              have qq36 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) qq35
                                              have qq37 := Cash.Proof.heqMul _ _ _ qq30 (Cash.Proof.mulL _ _ _ _ _ _ qq31 qq33 qq36)
                                              have qq38 := Cash.Proof.preL u.val _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                                              have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
                                              have qq40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 u.val) (@Cash.Proof.normAtom ℝ qq4 (qq2⁻¹)) qq39
                                              have qq41 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 u.val qq2) qq40
                                              have qq42 := Cash.Proof.normSub _ _ _ _ _ qq41 qq7 (@Cash.Proof.aj ℝ _ _ _)
                                              have qq44 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
                                              have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
                                              have qq46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 qq2) qq45
                                              let qq47 := Cash.Proof.pre u.val 1 Cash.Proof.eps
                                              have qq48 := @Cash.Proof.cLeaf ℝ qq4 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 u.val) qq48
                                              let qq50 := Cash.Proof.pre qq2 2 Cash.Proof.eps
                                              have qq51 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq50) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq47)
                                              have qq52 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq46 qq49 qq51) e
                                              have qq53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq47) rfl
                                              have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq50) rfl
                                              have qq55 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq47) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)
                                              have qq56 := Cash.Proof.heqMul _ _ _ qq52 (Cash.Proof.mulL _ _ _ _ _ _ qq53 qq54 qq55)
                                              have qq57 := Cash.Proof.preL qq2 _ _ _ 2 (@Cash.Proof.epsL ℝ qq4 qq13)
                                              have qq58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq57 rfl
                                              let qq59 := Cash.Proof.pre u.val 1 qq13
                                              have qq60 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq59) qq35
                                              have qq61 := Cash.Proof.heqMul _ _ _ qq56 (Cash.Proof.mulL _ _ _ _ _ _ qq39 qq58 qq60)
                                              have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq59) (@Eq.refl Bool true)
                                              have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq34) (@Eq.refl Bool true)
                                              have qq64 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq34)
                                              have qq65 := Cash.Proof.heqMul _ _ _ qq61 (Cash.Proof.mulL _ _ _ _ _ _ qq62 qq63 qq64)
                                              have qq68 := fun (qq1 : ¬u.val / qq2 ≤ qq2) => have qq43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq42 (Cash.Proof.negLE _ _ _ qq1) :); have qq66 := (Cash.Proof.hadd _ _ _ _ _ qq43 qq65
                                                (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq59 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                have qq67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq37 qq66 (@Cash.Proof.both ℝ _ qq35 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq34 _ _ (@Eq.refl Bool true)) qq6
                                                (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq67 :)
                                              exact Classical.byContradiction qq68)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              let qq4 := Cash.Proof.pre t.val 1 Cash.Proof.eps
                                              have qq5 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
                                              have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 t.val) qq3 qq5
                                              have qq7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq6 (Factor.pos t)
                                              have qq8 := Eq.trans (@Cash.Rules.div_rule ℝ qq2 0 t.val) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mzl ℝ _ _))
                                              have qq9 := @Cash.Proof.cLeaf ℝ qq2 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 t.val) qq9
                                              have qq11 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
                                              have qq14 := fun (qq1 : ¬0 / t.val ≤ t.val) => have qq12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq8 qq10 qq11) (Cash.Proof.negLE _ _ _ qq1) :);
                                                (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq7 qq12 qq9) :)
                                              exact Classical.byContradiction qq14))


lemma germ_warm (s : Finset (FinPlace K)) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (M.germ (x+y) - M.germ (x + (z w).returned w)) ≤ b := by
  obtain ⟨C,hC⟩ := M.warm_compare x y
  have d : Tendsto (fun t : Factor => (t.prod t).val) atBot (𝓝 0) := by
    simpa using! drip.mul drip
  have l (w) := (M.mixed x y drip d).sub
    ((M.mixed x ((z w).returned w) drip d).add (drip.const_mul C))
  simp only [mul_zero,add_zero] at l
  refine le_of_tendsto' (tendsto_finsetSum (spots s) (fun w _ => l w)) ?_
  intro t
  choose p hp using fun w => hC w t (t.prod t) rfl (z w)
  refine le_trans ?_ ((Finset.sum_le_sum (fun w _ => hp w)).trans (h p))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact sub_le_sub (M.product (t.prod t).pos _ s) le_rfl

end Atlas
end OAI.NumberTheory.RankCircuits.PF
