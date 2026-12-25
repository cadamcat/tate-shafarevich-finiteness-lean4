-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.BooksLimit

/-!
# Dilation, zoom, and paying
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


abbrev Factor : Type := Set.Ioi (0 : ℝ)


def Factor.prod (a b : Factor) : Factor := ⟨a.val * b.val,Set.mem_Ioi.mpr (mul_pos (Set.mem_Ioi.mp a.2) (Set.mem_Ioi.mp b.2))⟩

lemma Factor.pos (a : Factor) : 0 < a.val := a.2

lemma Menu.scale_prod (m : Menu S K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    m.scale _ (mul_pos hr hs) = (m.scale s hs).scale r hr := by
  simp [Menu.scale,Card.scale,Scene.mul_smul_site hr.le hs.le, div_eq_mul_inv,mul_assoc]

lemma Menu.scale_pay (m : Menu S K) {r} (hr : 0 < r) {d e} (he : e = d / r) :
    (m.scale r hr).pay d = (m.pay e).scale r hr := by
  simp [Menu.scale,Menu.pay,Card.scale,Card.pay,he,mul_div_assoc',div_mul_eq_mul_div]

lemma Menu.pay_zero (m : Menu S K) : m.pay 0 = m := by
  simp [Menu.pay,Card.pay]

variable (x y : Bag S K)

namespace Bag

def scale (r : Factor) (x : Bag S K) : Bag S K := x.map (Menu.scale r.val r.pos)

lemma scale_add (r) : scale r (x+y) = scale r x + scale r y := Multiset.map_add ..

lemma pay_add (d) : pay d (x+y) = pay d x + pay d y := Multiset.map_add ..

lemma scale_prod (r s) : scale (Factor.prod r s) x = scale r (scale s x) := by
  unfold scale
  rw [Multiset.map_map]
  exact congrArg (Multiset.map · x) (funext fun m => m.scale_prod r.pos s.pos)




lemma scale_pay (r : Factor) {d e : ℝ} (he : e = d / r.val) :
    pay d (scale r x) = scale r (pay e x) := by
  unfold pay scale
  simp only [Multiset.map_map]
  exact congrArg (Multiset.map · x) (funext fun m => m.scale_pay r.pos he)

lemma zero_pay : pay 0 x = x := by
  simp [pay, show Menu.pay (S:=S) (K:=K) 0 = id from funext Menu.pay_zero]

lemma pay_empty (d : ℝ) : pay d (0 : Bag S K) = 0 := rfl
end Bag

-- zoom
variable {a : Air K} {c c' : ℝ}

lemma Menu.scale_play (m : Menu S K) (i : State S a.v a.na c)
    {r} (hr : 0 < r) (e : c' = c / r) :
    (m.scale r hr).play a.σ i = m.play a.σ (i.zoom r hr c' e) := by
  unfold Menu.play
  refine iSup_congr ?_
  rintro (_|j)
  · rfl
  · simp [Menu.action,Menu.scale,Card.play,Card.scale,Round.zoom_cost,State.zoom_t,
      div_eq_mul_inv,mul_assoc]

variable [NumberField K]

lemma Menu.scale_eval (m : Menu S K) (h : Valid a c) (p : a.Rep S c)
    {r} (hr : 0 < r) (e : c' = c / r) :
    (m.scale r hr).eval a.σ p = m.eval a.σ (p.zoom r hr c' e) := by
  refine tendsto_nhds_unique (m.scale r hr |>.tendsto a.σ p h.mode) ?_
  subst c'
  have t := m.tendsto a.σ (p.zoom r hr _ rfl) (h.mode.zoom hr)
  rw [Rep.zoom_f,tendsto_map'_iff] at t

  exact t.congr' (Eventually.of_forall fun i => (m.scale_play i hr rfl).symm)

omit [NumberField K] in
lemma Air.profile_one (p : a.Rep S c) (m : Menu S K) :
    a.profile p {m} = m.eval a.σ p := by simp [Air.profile,Bag.total]

lemma Air.zoom_eq (h : Valid a c) (p : a.Rep S c) (r : Factor) (e : c' = c/r.val) :
    a.profile p (x.scale r) = a.profile (p.zoom r.val r.pos c' e) x := by
  unfold Air.profile Bag.total Bag.scale
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,Multiset.map_map]
  exact congrArg (fun f => (Multiset.map f x).sum) (funext fun m => m.scale_eval h p r.pos e)

lemma Air.bounded (h : Valid a c) :
    Mean.Bounded (fun p : a.Rep S c => a.profile p x) := by
  induction x using Multiset.induction_on with
  | empty => simp only [map_zero]; exact .const 0
  | cons m x ih =>
    simp only [← Multiset.singleton_add,map_add,Air.profile_one]
    exact (m.bounded a.σ h.mode).add ih

lemma Menu.pay_bound (m : Menu S K) (h : Valid a c) :
    ∃ C, ∀ (p : a.Rep S c) (d δ : ℝ), 0 ≤ δ → d ≤ δ →
      (m.pay d).eval a.σ p ≤ m.eval a.σ p + C*δ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => (m.card i).bill)).bddAbove
  refine ⟨|b|,fun p d δ hn hd => le_of_tendsto_of_tendsto'
    ((m.pay _).tendsto _ p h.mode) ((m.tendsto _ p h.mode).add_const _) ?_⟩

  intro i
  refine (m.pay d).play_le _ _ ((m.floor_le a.σ i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              have q2 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) b
                                                              have q6 := fun (q1 : ¬play m a.σ i ≤ play m a.σ i + |b| * δ) => have q3 : (0 : ℝ) ≤ (|b|) := ((And.left q2) :);
                                                                have q4 : ((play m a.σ i + |b| * δ) : ℝ) < (play m a.σ i) := ((not_le.mp q1) :);
                                                                (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr hn)) + q4 : (0 : ℝ) < 0) :)
                                                              exact Classical.byContradiction q6))) ?_
  intro (j : m.I)
  have hv := m.card_le a.σ i j
  have hw : (m.card j).bill ≤ b := hb (Set.mem_range_self j)
  unfold Card.play at hv
  simp only [pay,Card.pay,Card.play]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) b
   have q7 := fun (q1 : ¬(m.card j).score i.t + d * (m.card j).bill + (m.card j).rate * Round.cost a.σ ((m.card j).round i.t) (m.card j).site i ≤ play m a.σ i + |b| * δ) => have q3 : (b : ℝ) ≤ (|b|) := ((And.left (And.right q2)) :);
     have q4 : (0 : ℝ) ≤ ((m.card j).bill) := ((@Card.nonneg S K qi1 (m.card j)) :); have q5 : ((play m a.σ i + |b| * δ) : ℝ) < ((m.card j).score i.t + d * (m.card j).bill + (m.card j).rate * Round.cost a.σ ((m.card j).round i.t)
                                                                                       (m.card j).site i) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr hn)) + (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr q4)) + q5 + (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hw)) + hv : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

lemma Air.pay_bound (h : Valid a c) :
    ∃ C, ∀ (p : a.Rep S c) (d δ : ℝ), 0 ≤ δ → d ≤ δ →
      a.profile p (x.pay d) ≤ a.profile p x + C*δ := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨0,by simp [Bag.pay_empty]⟩
  | cons m x ih =>
    obtain ⟨A,hA⟩ := m.pay_bound h
    obtain ⟨B,hB⟩ := ih
    refine ⟨A+B,fun p d δ hn hd => ?_⟩
    rw [← Multiset.singleton_add,Bag.pay_add,show Bag.pay d {m} = {m.pay d}
      by simp [Bag.pay]]
    simp only [map_add,Air.profile_one]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     have q6 := fun (q1 : ¬Menu.eval (Menu.pay d m) a.σ p + DFunLike.coe (profile a p) (Bag.pay d x) ≤ Menu.eval m a.σ p + DFunLike.coe (profile a p) x + (A + B) * δ) =>
       have q2 : ((DFunLike.coe (profile a p) (Bag.pay d x)) : ℝ) ≤ (DFunLike.coe (profile a p) x + B * δ) := ((hB p _ _ hn hd) :);
       have q3 : ((Menu.eval m a.σ p + DFunLike.coe (profile a p) x + (A + B) * δ) : ℝ) < (Menu.eval (Menu.pay d m) a.σ p + DFunLike.coe (profile a p) (Bag.pay d x)) := ((not_le.mp q1) :);
       have q4 : ((Menu.eval (Menu.pay d m) a.σ p) : ℝ) ≤ (Menu.eval m a.σ p + A * δ) := ((hA p _ _ hn hd) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)

end OAI.NumberTheory.RankCircuits.PF
