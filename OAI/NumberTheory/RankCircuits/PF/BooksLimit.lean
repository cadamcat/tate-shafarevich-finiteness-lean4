-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Fit

/-!
# Double limits of book values

We conclude the comparisons needed for extraction: product, place-wise
upper, and a difference bound by a price representative that may depend
on the comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis

abbrev Bag (S : Scene) (K : Type) [Field K] := Multiset (Menu S K)

def Bag.total (g : Menu S K → ℝ) : Bag S K →+ ℝ where
  toFun x := (x.map g).sum
  map_zero' := by simp
  map_add' := by simp

def Air.profile (a : Air K) {c} (p : a.Rep S c) : Bag S K →+ ℝ :=
  Bag.total (fun m => m.eval a.σ p)

def Bag.pay (c : ℝ) (x : Bag S K) : Bag S K := x.map (Menu.pay c)

def Listing.bag (l : Listing S K) : Bag S K :=
  Finset.univ.val.map l.menu

lemma Listing.pay_bag (l : Listing S K) (d : ℝ) : (l.pay d).bag = l.bag.pay d := by
  rw [Bag.pay,bag,bag,Multiset.map_map]
  rfl

lemma Listing.profile_bag (l : Listing S K) (a : Air K) {c} (p : a.Rep S c) :
    a.profile p l.bag = ∑ i, (l.menu i).eval a.σ p := by
  simp only [Air.profile,Bag.total,AddMonoidHom.coe_mk,ZeroHom.coe_mk,bag,Multiset.map_map]
  rfl


def Bag.list (x : Bag S K) : Listing S K :=
  ⟨Fin x.toList.length,x.toList.get⟩

lemma Bag.bag_list (x : Bag S K) : x.list.bag = x := by
  change Finset.univ.val.map x.toList.get = x
  rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]

lemma Listing.empty_bag : (Listing.empty (S := S) (K := K)).bag = 0 := by
  simp [empty,bag]
  exact Finset.univ_eq_empty

variable [NumberField K]

def record (a : Air K) (c : ℝ) (l : Listing S K) (i : Trail.Index S) := book i.1 a c l i.2

private lemma depChoice {A : Type*} {B : A → Type*} [∀ i, Nonempty (B i)]
    {p : ∀ i, B i → Prop} {l : Filter A} (h : ∀ᶠ i in l, ∃ y, p i y) :
    ∃ f : (∀ i, B i), ∀ᶠ i in l, p i (f i) := by
  choose! f hf using fun i (hi : ∃ y, p i y) => hi
  exact ⟨f,h.mono hf⟩

namespace Atlas
variable (M : Atlas S) {a : Air K} {c : ℝ}

def V (a : Air K) (c : ℝ) (x : Bag S K) :=
  limUnder M.f (record a c x.list)

lemma empty (hv : Valid a c) :
    Tendsto (record a c Listing.empty) M.f (𝓝 0) :=
  M.tendsto fun C => book_empty C hv

variable [Price.Geometry]

lemma diff_ev (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, ∀ r > a.profile p l.bag - a.profile p l'.bag,
      ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
  have : ∀ C : Chart S, ∀ n, Nonempty (LocalPrice C a c n) :=
    fun C n => local_nonempty C hv.nn n
  choose f hf using fun C : Chart S => depChoice (book_difference C hv l l')
  let T : Trail S a c := ⟨f,fun C => (hf C).mono (fun _ h => h.1)⟩
  obtain ⟨p,hp⟩ := T.representative M hv

  let P (k : Listing S K) i := ∑ j, (k.menu j).play a.σ (T.mark i)
  have tend (k : Listing S K) : Tendsto (P k) M.f (𝓝 (a.profile p k.bag)) := by
    rw [Listing.profile_bag]
    exact tendsto_finsetSum _ (fun _ _ => hp _)
  have hd := ((tend l).sub (tend l')).add (small_η.comp M.snd)
  rw [add_zero] at hd
  have ev : ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ P l i - P l' i + η i.2 :=
    M.eventually (fun C => (hf C).mono fun _ h => h.2)
  exact ⟨p,fun _ h => (ev.and (hd.eventually (ge_mem_nhds h))).mono fun _ k => k.1.trans k.2⟩


lemma limit_exists (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (limUnder M.f (record a c l))) := by
  have bound l l' : ∃ r, ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
    obtain ⟨p,h⟩ := M.diff_ev hv l l'
    exact ⟨_,h _ (lt_add_one _)⟩
  obtain ⟨b,hb⟩ := bound l Listing.empty
  obtain ⟨d,hd⟩ := bound Listing.empty l
  have ev : ∀ᶠ i in M.f, record a c l i ∈ Set.Icc (-1-d) (b+1) := by
    filter_upwards [hb,hd,(M.empty hv).eventually (Icc_mem_nhds
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
           have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q10 := fun (q1 : @Not (@LT.lt ℝ _ (-1) 0)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q5 q6) (Cash.Proof.negLT _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q7
             (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
           exact Classical.byContradiction q10) : (-1:ℝ)<0) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                                                 have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                                 have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q10 := fun (q1 : @Not (@LT.lt ℝ _ 0 1)) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                                   have q9 := (Cash.Proof.hadd _ _ _ _ _ q7 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q8 :); (Cash.Proof.hfalse q9 :)
                                                                 exact Classical.byContradiction q10) : (0:ℝ)<1))] with i hi hi' h
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.normAtom ℝ q2 (record a c Listing.empty i)
                        have q4 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q4
                        have q6 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q7 := Cash.Proof.normSub _ _ _ _ _ q3 (Cash.Proof.normNeg _ _ _ q5 q6) (@Cash.Proof.ajs ℝ _ _ _)
                        have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@And.left _ _ h)
                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (record a c l i)) q9
                        have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps))
                        have q12 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q15 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q3 q10 q11) q14
                        have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 hi'
                        have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 d) q18
                        have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
                        have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                          (record a c l i) 1 Cash.Proof.eps))
                        have q22 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q19 q20) q10 q21
                        have q26 := fun (q1 : ¬-1 - d ≤ record a c l i) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q17 q23
                          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) q18 (@Cash.Proof.azr ℝ _ _)) q9 (@Cash.Proof.azr ℝ _ _)) :);
                          have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q4 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q25 :)
                        exact Classical.byContradiction q26)
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.normAtom ℝ q2 (record a c Listing.empty i)
                        have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps))
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q3 q4) q5
                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (And.right h)
                        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (record a c l i)) (Cash.Proof.normNeg _ _ _ q3 q4) (@Cash.Proof.ajs ℝ _ _ _)
                        have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (record a c Listing.empty i) 1 Cash.Proof.eps))
                          (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps)))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (Cash.Proof.normNeg _ _ _ q8 q11) q12
                        have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hi
                        have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) q17
                        have q19 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (record a c l i) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                          (Cash.Proof.pre b 1 Cash.Proof.eps))
                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (record a c l i)) q18 (Cash.Proof.right0 _ _ _ _ _ q19 q20)
                        have q25 := fun (q1 : ¬record a c l i ≤ b + 1) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q14 q22
                          (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) q16 (@Cash.Proof.azr ℝ _ _)) :);
                          have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q24 :)
                        exact Classical.byContradiction q25))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (M.double.map (record a c l))
    (le_principal_iff.mpr ev)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma limit_diff (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, limUnder M.f (record a c l) - limUnder M.f (record a c l') ≤
      a.profile p l.bag - a.profile p l'.bag := by
  obtain ⟨p,h⟩ := M.diff_ev hv l l'
  exact ⟨p,le_of_forall_gt_imp_ge_of_dense fun _ hr => le_of_tendsto
    ((M.limit_exists hv l).sub (M.limit_exists hv l')) (h _ hr)⟩


lemma diff (hv : Valid a c) (x y : Bag S K) :
    ∃ p : a.Rep S c, M.V a c x - M.V a c y ≤ a.profile p x - a.profile p y := by
  simpa only [Bag.bag_list,V] using M.limit_diff hv x.list y.list

lemma limit (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (M.V a c l.bag)) := by
  have h (m k : Listing S K) (e : m.bag = k.bag) :
      limUnder M.f (record a c m) ≤ limUnder M.f (record a c k) := by
    obtain ⟨_,hi⟩ := M.limit_diff hv m k
    rwa [e,sub_self,sub_nonpos] at hi
  unfold V
  rw [le_antisymm (h _ l (Bag.bag_list _)) (h l _ (Bag.bag_list _).symm)]
  exact M.limit_exists hv l

lemma V_zero (hv : Valid a c) : M.V a c 0 = 0 :=
  by simpa only [Listing.empty_bag] using tendsto_nhds_unique (M.limit hv Listing.empty) (M.empty hv)

lemma list_limit (hv : Valid a c) (x : Bag S K) :
    Tendsto (record a c x.list) M.f (𝓝 (M.V a c x)) :=
  M.limit_exists hv _


lemma upper (hc : 0 < c) (x : Bag S K) (w : Place K) :
    M.V (warm w) c x ≤ M.V (cold K) 0 (x.pay (compRate w c)) := by
  have t := M.limit .base (x.list.pay (compRate w c))
  rw [Listing.pay_bag,Bag.bag_list] at t
  refine le_of_forall_pos_le_add (fun δ hd => le_of_tendsto_of_tendsto
    (M.list_limit (.place w hc) x) (t.add_const δ) ?_)
  exact M.eventually fun C => book_upper C x.list hc w hd

lemma product (hc : 0 < c) (x : Bag S K) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, M.V (cold K) 0 x ≤ ∑ w ∈ spots s, M.V (warm w) c x :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun _ _ => M.list_limit .base x)
    (tendsto_finsetSum _ fun w _ => M.list_limit (.place w hc) x)
    (fun i => book_product i.1 x.list hc i.2 s)

end Atlas
end OAI.NumberTheory.RankCircuits.PF
