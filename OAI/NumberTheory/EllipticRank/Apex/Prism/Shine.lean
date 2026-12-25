-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Seek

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

lemma Chunk.Wet.divide {c : Chunk} {R : c.Slot → ℝ} {q d : ℝ}
    (w : c.Wet R q) (hd : 0 < d) :
    c.Wet (fun s => R s/d) q := by
  refine ⟨w.q_pos,w.q_le,fun s => div_pos (w.rate s) hd,fun h => ?_⟩
  rcases w.service h with ⟨l,m,e⟩ | ⟨x,y,xp,yp,xr,yr,n,le⟩
  · refine Or.inl ⟨l,m,fun i k => ?_⟩
    rw [← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (e i k) hd.le
  · refine Or.inr ⟨_,_,div_pos xp hd,div_pos yp hd,by simp [xr],by simp [yr],n,?_⟩
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right le hd.le

lemma Grouping.coverZ_interior_scale (G : Grouping A) (z : G.Z)
    {p} (hp : p ∈ interior {r | G.CoverZ z r}) {c : ℝ} (hc : 0 < c) :
    c • p ∈ interior {r | G.CoverZ z r} := by
  rw [mem_interior_iff_mem_nhds] at *
  refine Filter.mem_of_superset
    ((((continuous_const (y := c⁻¹)).smul continuous_id').tendsto (c • p))
      (by rwa [inv_smul_smul₀ hc.ne'] :
        {r | G.CoverZ z r} ∈ nhds (c⁻¹ • c • p))) ?_
  rintro q ⟨i,e,h⟩
  change c⁻¹ • q ∈ _ at h
  exact ⟨i,e,by simpa [smul_inv_smul₀ hc.ne'] using Sector.smul hc.le h⟩

namespace Prism.Valid
open Laser

variable {P : Prism A} {r : ℝ} (g : P.Valid r)
include g

variable (a)

lemma good : (g.stencil a).Good where
  compact_slot s := compact_zone s.1.1 (g.bulb_good s)
  compact_out j := compact_zone j.1.1 (g.gz j).toGood
  kept_has := g.edge
  kept_sum := g.sum
  scores := g.scores
  high k := mul_pos (mul_pos (P.T.c_pos k.1) (show 0 < 1-2*P.T.q by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     have q4 := And.right (And.right (And.right (Tint.Good.tiny (tint g))))
                                                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                     have q10 := fun (q1 : ¬0 < 1 - 2 * P.T.q) => have q3 : ((1 - 2 * P.T.q) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q6 : (P.T.q : ℝ) ≤ (1 / 10 ^ 6) := ((And.right q4) :);
                                                                       have q7 : (0 : ℝ) < P.T.h := ((And.left (Tint.Good.tiny (tint g))) :); have q8 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right (Tint.Good.tiny (tint g)))) :);
                                                                       (lt_irrefl _ (by linear_combination q3 + 1000000 * q6 + 999998 * q7 + 999998 * q8 : (0 : ℝ) < 0) :)
                                                                     exact Classical.byContradiction q10))) beat_pos
  wet k := (g.facet k.2).wet.divide (P.T.c_pos k.1)
  rate s := rate_zone (a := a) (X := P.bulb s) s.1.1 ((g.stencil a).slot s) (g.bulb_money s)

def beacon : Beacon A a :=
  ⟨P.T,P.G,P.fleet,g.stencil a,fun j => (P.screen j).tag⟩

lemma beacon_good : (g.beacon a).Good where
  tint := g.tint
  range := g.range
  groups := g.grouping
  bank := g.good a
  edge _ := rfl
  cover := g.cover
  low k := by
    change P.T.c k.1 * _ * _ ≤ _
    exact mul_le_mul_of_nonneg_right
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
           have q8 := And.right (And.right (And.right (Tint.Good.tiny (tint g))))
           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q17 := fun (q1 : ¬Tint.c P.T k.1 * (1 - 2 * P.T.q) ≤ 2) => have q4 : ((Tint.c P.T k.1) : ℝ) ≤ (2 - 32 * P.T.q) := ((Tint.Good.right (tint g) k.1) :); have q5 : (0 : ℝ) < P.T.h := ((And.left (Tint.Good.tiny (tint g))) :);
             have q6 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right (Tint.Good.tiny (tint g)))) :); have q7 : (2 : ℝ) < (Tint.c P.T k.1 * (1 - 2 * P.T.q)) := ((not_le.mp q1) :); have q10 : (P.T.q : ℝ) ≤ (1 / 10 ^ 6) := ((And.right q8) :);
             have q11 : (0 : ℝ) < P.T.h := ((And.left (Tint.Good.tiny (tint g))) :); have q12 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right (Tint.Good.tiny (tint g)))) :);
             have q13 : ((1 + 32 * P.T.q) : ℝ) ≤ (Tint.c P.T k.1) := ((Tint.Good.left (tint g) k.1) :); have q14 : (0 : ℝ) < P.T.h := ((And.left (Tint.Good.tiny (tint g))) :); have q15 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right
             (Tint.Good.tiny (tint g)))) :); (lt_irrefl _ (by linear_combination q4 + 32 * q5 + 32 * q6 + q7 + 2 * (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg
                                                                (by norm_num : (0 : ℝ) ≤ 1000000) (sub_nonneg.mpr q10)) (mul_pos (by norm_num : (0 : ℝ) < 1000032) (sub_pos.mpr q11))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000032)
                                                                (sub_nonneg.mpr q12))) (sub_nonneg.mpr q13)) (add_pos_of_pos_of_nonneg (sub_pos.mpr q14) (sub_nonneg.mpr q15))) : (0 : ℝ) < 0) :)
           exact Classical.byContradiction q17)) beat_pos.le
  level j p hp := by
    change P.T.c j.1.1 * (1 - 2*P.T.q) * beat ≤ beat * (p : Space ι).fst
    erw [mul_comm _ beat, ← fst_u j.1.1 p]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           have q3 := Facet.GoodZ.shell (gz g j) _ (@interior_subset _ _ _ _ hp)
           have q6 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (u j.fst.1 p none - 1)
           have q9 := fun (q1 : ¬1 - 2 * P.T.q ≤ u j.fst.1 p none) => have q4 : ((|u j.fst.1 p none - 1|) : ℝ) ≤ (2 * P.T.q) := (q3 :); have q5 : ((u j.fst.1 p none) : ℝ) < (1 - 2 * P.T.q) := ((not_le.mp q1) :);
             have q7 : ((-(u j.fst.1 p none - 1)) : ℝ) ≤ (|u j.fst.1 p none - 1|) := ((And.left (And.right (And.right q6))) :); (lt_irrefl _ (by linear_combination q4 + q5 + q7 : (0 : ℝ) < 0) :)
           exact Classical.byContradiction q9))
      (P.T.c_pos _).le) beat_pos.le
  margin j p hp := by
    refine ⟨?_,g.z_ext j p hp⟩
    rw [← c_u j.1.1 p]
    exact P.G.coverZ_interior_scale _ ((g.gz j).cover
      (home _ (g.gz j).toGood hp)) (P.T.c_pos _)

lemma credit :
    (g.stencil a).credit =
      (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.T.n * ∑ᶠ k, (P.F k).fuel) := by
  change (∑ k : P.fleet.I, P.h k *
    (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q) = _
  have e (k : P.fleet.I) :
      P.h k * (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q =
        (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.F k.2).fuel := by
    simp only [h,Chunk.payoff,Facet.fuel,← Finset.sum_div]
    have := P.T.c_pos k.1
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype]
  change _ * (∑ᶠ k : P.T.Bin × P.K, (P.F k.2).fuel) = _
  let := Fintype.ofFinite P.K
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Tint.Bin]

lemma high : beat * r ≤ (g.stencil a).credit := by
  rw [g.credit]
  have t := g.tint.tiny
  have s : (1 - 1000*P.T.q) ≤
      (1-2*P.T.q) * (1-20*P.T.q) * (1-600*P.T.q) := by
    have h : 1-22*P.T.q ≤ (1-2*P.T.q)*(1-20*P.T.q) := by nlinarith
    exact le_trans (by nlinarith [g.tint.q_pos])
      (mul_le_mul_of_nonneg_right h (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q9 := fun (q1 : ¬0 ≤ 1 - 600 * P.T.q) => have q3 : ((1 - 600 * P.T.q) : ℝ) < 0 := ((not_le.mp q1) :); have q5 : (P.T.q : ℝ) ≤ (1 / 10 ^ 6) := ((And.right (And.right (And.right
                                           (And.right t)))) :); have q6 : (0 : ℝ) < P.T.h := ((And.left t) :); have q7 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right t)) :);
                                           (lt_irrefl _ (by linear_combination q3 + 1000000 * q5 + 999400 * q6 + 999400 * q7 : (0 : ℝ) < 0) :)
                                         exact Classical.byContradiction q9)))
  have nf : 0 ≤ ∑ᶠ k, (P.F k).fuel :=
    finsum_nonneg fun k => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ((g.facet k).wet.rate _).le
  rw [mul_assoc beat, mul_assoc beat]
  refine mul_le_mul_of_nonneg_left ?_ beat_pos.le
  apply le_of_mul_le_mul_right _ g.tint.h_pos
  refine g.payoff.trans ?_
  calc
    _ ≤ ((1-2*P.T.q) * (1-20*P.T.q)) * ((P.T.n*P.T.h) * ∑ᶠ k, (P.F k).fuel) := by
      rw [← mul_assoc _ (P.T.n*P.T.h)]
      gcongr ?_ * _
      refine (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ Real.log 2)).trans ?_
      rw [mul_assoc _ (1-600*P.T.q)]
      exact mul_le_mul_of_nonneg_left g.tint.count (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                        have q13 := fun (q1 : ¬0 ≤ (1 - 2 * P.T.q) * (1 - 20 * P.T.q)) => have q5 : (P.T.q : ℝ) ≤ (1 / 10 ^ 6) := ((And.right (And.right (And.right (And.right t)))) :);
                                                          have q6 : (0 : ℝ) < P.T.h := ((And.left t) :); have q7 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right t)) :); have q8 : (P.T.q : ℝ) ≤ (1 / 10 ^ 6) := ((And.right (And.right
                                                          (And.right (And.right t)))) :); have q9 : (0 : ℝ) < P.T.h := ((And.left t) :); have q10 : (P.T.h : ℝ) ≤ P.T.q := ((And.left (And.right t)) :);
                                                          have q11 : (((1 - 2 * P.T.q) * (1 - 20 * P.T.q)) : ℝ) < 0 := ((not_le.mp q1) :);
                                                          (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000) (sub_nonneg.mpr q5)) (mul_pos
                                                                             (by norm_num : (0 : ℝ) < 999998) (sub_pos.mpr q6))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 999998) (sub_nonneg.mpr q7))) (add_pos_of_pos_of_nonneg
                                                                             (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000) (sub_nonneg.mpr q8)) (mul_pos (by norm_num : (0 : ℝ) < 999980) (sub_pos.mpr q9)))
                                                                             (mul_nonneg (by norm_num : (0 : ℝ) ≤ 999980) (sub_nonneg.mpr q10)))) + q11 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction q13))
    _ = _ := by ring

end Prism.Valid

/-- Band expansion from `Light` to Beacon. -/
theorem Light.shine {r} (h : Light A r) (a : Chart S ι) :
    ∃ B : Beacon A a, B.Good ∧ beat * r ≤ B.J.credit := by
  obtain ⟨P,g⟩ := h
  exact ⟨g.beacon a,g.beacon_good a,g.high a⟩

end OAI.NumberTheory.EllipticRank.Apex
