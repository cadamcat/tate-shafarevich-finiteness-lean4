-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Rate
public import OAI.NumberTheory.RankCircuits.PF.Goods

/-! Limit stock cost, continuous on finite cones. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open Filter Topology

lemma limit_between {I : Type*} {u : Ultrafilter I} {a b f : I → ℝ} {x y : ℝ}
    (ha : Tendsto a u (𝓝 x)) (hb : Tendsto b u (𝓝 y))
    (h : ∀ᶠ i in (u : Filter I), a i ≤ f i ∧ f i ≤ b i) :
    ∃ z, Tendsto f u (𝓝 z) := by
  have hk : ∀ᶠ i in (u : Filter I), f i ∈ Set.Icc (x-1) (y+1) := by
    filter_upwards [h, ha.eventually (lt_mem_nhds (show x-1 < x from by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q4 := fun (q1 : ¬x - 1 < x) => have q2 : (x : ℝ) ≤ (x - 1) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                                                                         exact Classical.byContradiction q4))),
      hb.eventually (gt_mem_nhds (show y < y+1 from by (set_option backward.isDefEq.respectTransparency false in
                                                        have q4 := fun (q1 : ¬y < y + 1) => have q2 : ((y + 1) : ℝ) ≤ y := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction q4)))]
    exact fun i h a b => ⟨a.le.trans h.1, h.2.trans b.le⟩

  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := x-1) (b := y+1)).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr hk)
  exact ⟨z,hz⟩

namespace Session

variable (s : Session P K) {a b : ℕ → Goods S K} {x y : Stock (Goods S K)}

def Q (x : Stock (Goods S K)) : ℝ :=
  sInf {r | ∃ a, Rate P a x ∧ Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r)}

variable [Fintype V] [Nonempty V]

private lemma inc_limit (a : ℕ → Goods S K) (h : Rate P b y) :
    ∃ z, Tendsto (fun n => P.ρ n * (s.raw (a n * b n) - s.raw (a n))) P.ultra (𝓝 z) ∧
      s.k * bill s.high y ≤ z ∧ z ≤ s.k * bill s.high y + P.spread * bill size y := by
  have hl := (h.cost _ s.high_mul).const_mul s.k
  have hu := hl.add ((h.cost _ size_mul).const_mul P.spread)
  have hz n : let lo := s.k * (P.ρ n * s.high (b n))
      let f := P.ρ n * (s.raw (a n * b n) - s.raw (a n))
      lo ≤ f ∧ f ≤ lo + P.spread * (P.ρ n * size (b n)) := by
    dsimp
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 qi3
                        have q3 := And.left (@raw_inc _ S K qi1 P s _ qi3 (a n) (b n))
                        have q7 := fun (q1 : ¬s.k * (P.ρ n * high s (b n)) ≤ P.ρ n * (raw s (a n * b n) - raw s (a n))) => have q2 : (0 : ℝ) < (P.ρ n) := ((@Market.ρpos V S P n) :);
                          have q4 : ((s.k * high s (b n)) : ℝ) ≤ (raw s (a n * b n) - raw s (a n)) := (q3 :); have q5 : ((P.ρ n * (raw s (a n * b n) - raw s (a n))) : ℝ) < (s.k * (P.ρ n * high s (b n))) := ((not_le.mp q1) :);
                          (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q4)) + q5 : (0 : ℝ) < 0) :)
                        exact Classical.byContradiction q7)
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 qi3
                        have q3 := And.right (@raw_inc _ S K qi1 P s _ qi3 (a n) (b n))
                        have q7 := fun (q1 : ¬P.ρ n * (raw s (a n * b n) - raw s (a n)) ≤ s.k * (P.ρ n * high s (b n)) + Market.spread P * (P.ρ n * size (b n))) => have q2 : (0 : ℝ) < (P.ρ n) := ((@Market.ρpos V S P n) :);
                          have q4 : ((raw s (a n * b n) - raw s (a n)) : ℝ) ≤ (s.k * high s (b n) + Market.spread P * size (b n)) := (q3 :);
                          have q5 : ((s.k * (P.ρ n * high s (b n)) + Market.spread P * (P.ρ n * size (b n))) : ℝ) < (P.ρ n * (raw s (a n * b n) - raw s (a n))) := ((not_le.mp q1) :);
                          (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q4)) + q5 : (0 : ℝ) < 0) :)
                        exact Classical.byContradiction q7))
  obtain ⟨z,t⟩ := limit_between hl hu (Eventually.of_forall hz)
  exact ⟨z,t, le_of_tendsto_of_tendsto' hl t (fun n => (hz n).1),
    le_of_tendsto_of_tendsto' t hu (fun n => (hz n).2)⟩


private lemma same_limit {r r' : ℝ} (ha : Rate P a x) (hb : Rate P b x)
    (ta : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r))
    (tb : Tendsto (fun n => P.ρ n * s.raw (b n)) P.ultra (𝓝 r')) :
    r = r' := by
  have aux {a c : ℕ → Goods S K} {r : ℝ} (hc : Rate P c 0)
      (t : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r)) :
      Tendsto (fun n => P.ρ n * s.raw (a n * c n)) P.ultra (𝓝 r) := by
    obtain ⟨z,hz,h⟩ := s.inc_limit a hc
    simp only [map_zero,mul_zero,add_zero] at h
    simpa only [le_antisymm h.2 h.1,zero_add,mul_sub,sub_add_cancel]
      using hz.add t
  obtain ⟨c,d,hc,hd,e⟩ := ha.equalize hb
  exact tendsto_nhds_unique (aux hc ta) (by simpa only [e] using aux hd tb)

lemma limit (ha : Rate P a x) :
    Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 (s.Q x)) := by
  obtain ⟨z,hz,_⟩ := s.inc_limit (fun _ => 1) ha
  have t : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 z) := by
    simpa [mul_sub] using hz.add (P.ρsmall.mul_const (s.raw 1))
  have e : s.Q x = z :=
    IsLeast.csInf_eq ⟨⟨a,ha,t⟩, fun _ ⟨_,hb,tb⟩ => (s.same_limit ha hb t tb).le⟩
  exact e.symm ▸ t


lemma Q_inc (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.k * bill s.high y ≤ s.Q (x+y) - s.Q x ∧
    s.Q (x+y) - s.Q x ≤ s.k * bill s.high y + P.spread * bill size y := by
  obtain ⟨a,ha⟩ := P.realize hx
  obtain ⟨b,hb⟩ := P.realize hy
  obtain ⟨z,hz,h⟩ := s.inc_limit a hb
  have e := tendsto_nhds_unique ((s.limit (ha.mul hb)).sub (s.limit ha))
    (by simpa only [mul_sub] using hz)
  exact e.symm ▸ h

@[simp] lemma Q_zero : s.Q 0 = 0 :=
  tendsto_nhds_unique (s.limit .one) (by simpa using P.ρsmall.mul_const (s.raw 1))

def modulus (x y : Stock (Goods S K)) : ℝ :=
  s.k * bill s.high (x-y) + P.spread * bill size ((x ⊔ y) - y)

lemma Q_diff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.Q x - s.Q y ≤ s.modulus x y := by
  have h := (s.Q_inc hx (sub_nonneg.mpr (le_sup_left (a := x) (b := y)))).1
  have g := (s.Q_inc hy (sub_nonneg.mpr (le_sup_right (b := y) (a := x)))).2
  rw [add_sub_cancel, map_sub] at h g
  rw [modulus, map_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   have q4 := fun (q1 : ¬Q s x - Q s y ≤ s.k * (DFunLike.coe (bill (high s)) x - DFunLike.coe (bill (high s)) y) + Market.spread P * DFunLike.coe (bill size) (x ⊔ y - y)) =>
     have q2 : ((s.k * (DFunLike.coe (bill (high s)) x - DFunLike.coe (bill (high s)) y) + Market.spread P * DFunLike.coe (bill size) (x ⊔ y - y)) : ℝ) < (Q s x - Q s y) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination g + q2 + h : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q4)

end Session

namespace Offers
variable {E A : Type*} [TopologicalSpace A] {f g : A → Stock E}

lemma sub (h : Offers f) (k : Offers g) : Offers (fun a => f a - g a) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (continuous_const (y := -1)))


lemma max (h : Offers f) (k : Offers g) : Offers (fun a => f a ⊔ g a) :=
  ⟨fun i => (h.cont i).max (k.cont i), (h.fin.and k.fin).mono
    (fun _ t a i hi => by simp [t.1 a i hi,t.2 a i hi])⟩

end Offers

namespace Session
variable (s : Session P K) {A : Type*} [TopologicalSpace A]
  {f g : A → Stock (Goods S K)}

lemma cont_modulus (h : Offers f) (k : Offers g) :
    Continuous (fun a => s.modulus (f a) (g a)) := by
  unfold modulus
  apply Continuous.add
  · exact continuous_const.mul ((h.sub k).pay (p := fun _ => s.high) (fun _ => continuous_const))
  · exact continuous_const.mul (((h.max k).sub k).pay (p := fun _ => size) (fun _ => continuous_const))

lemma cont [Fintype V] [Nonempty V] (h : Offers f) (hp : ∀ a, 0 ≤ f a) :
    Continuous (fun a => s.Q (f a)) := by
  refine continuous_iff_continuousAt.mpr (fun a => tendsto_sub_nhds_zero_iff.mp ?_)
  have lo := (s.cont_modulus (Offers.const (f a)) h).tendsto a |>.neg
  have hi := (s.cont_modulus h (Offers.const (f a))).tendsto a
  have hz : s.modulus (f a) (f a) = 0 := by simp [modulus]
  simp only [hz, neg_zero] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun b => by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 _ qi2 qi3
                  have q5 := fun (q1 : ¬-modulus s (f a) (f b) ≤ Q s (f b) - Q s (f a)) => have q2 : ((Q s (f a) - Q s (f b)) : ℝ) ≤ (modulus s (f a) (f b)) := ((@Q_diff _ _ _ _ P s _ _ _ qi3 (hp a) (hp b)) :);
                    have q3 : ((Q s (f b) - Q s (f a)) : ℝ) < (-modulus s (f a) (f b)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                  exact Classical.byContradiction q5))
    (fun b => s.Q_diff (hp b) (hp a))

end Session
end OAI.NumberTheory.RankCircuits.PF
