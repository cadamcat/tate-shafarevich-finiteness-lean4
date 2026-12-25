-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Realize
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Diagonal

/-!
# Cold realization exists

Strictness is built into observation at standard precision. Completeness
uses FullStock, via diagonalization against the points of a Cauchy sequence.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Filter
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {D : Stage} {P : Cold C D}

namespace Cold.Covers

theorem strict (h : P.Covers) : D.Strict := by
  refine ⟨fun x => ⟨?_⟩⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  intro u v h
  refine (len_mono h.le).lt_of_ne ?_
  intro e
  apply h.not_ge
  obtain ⟨U, rfl⟩ := l.cut_surj u
  obtain ⟨V, rfl⟩ := l.cut_surj v
  rw [l.cut_le, le_here]
  have hg := l.st_gap V U
  rw [gap, inf_eq_right.mpr h.le, e, sub_self] at hg
  have := (hg.eq HasSt.zero).mp rfl
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   have q7 := Tropic.Op.subRow q5 (Obj.Sub.leak V U) (Tropic.Step.zero q5)
   have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Obj.Sub.leak V U - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Obj.Sub.leak V U) fun h => Tropic.Step.zero q5) }) 0
     (Obj.Sub.leak V U - 0) 7 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Obj.Sub.leak V U - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Obj.Sub.leak V U) fun h => Tropic.Step.zero q5) }) 3
     (Tropic.Step.zero q5) 7 rfl rfl
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Obj.Sub.leak V U - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Obj.Sub.leak V U) fun h => Tropic.Step.zero q5) }) 2
     (Obj.Sub.leak V U) 7 rfl rfl
   have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
   have q12 := Tropic.Lin.ofZero _ _ false (Obj.Sub.leak V U) _ q11
   have q13 := Tropic.Lin.ofGood _ _ false (Obj.Sub.leak V U) false _ _ q9 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (Obj.Sub.leak V U - 0)) (@Iff.refl _) this
   have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Obj.Sub.leak V U - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Obj.Sub.leak V U) fun h => Tropic.Step.zero q5) }) 1
     (Tropic.Step.one q5) 7 rfl rfl
   have q24 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Obj.Sub.leak V U - 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => Obj.Sub.leak V U) fun h => Tropic.Step.zero q5) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q26 := fun (q1 : ¬Much 2 (Obj.Sub.leak V U) 1) => have q16 := (fun (q15 : ¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (Obj.Sub.leak V U)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q20 := (fun (q3 : ¬Tropic.Cmp q5 q6 (Obj.Sub.leak V U) (Obj.Sub.leak V U - 0)) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q13
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q3) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q14) 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q6 q6 _ _ q22 _ _ q10
     (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 _ q6 q6 _ _ q10 _ _ q8 (Classical.byContradiction q20) q18 (@Tropic.Mag.rootMark q5 q6)) :);
     have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q22 q17 q21 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
   exact Classical.byContradiction q26)

theorem full [C.FullStock] (h : P.Covers) : D.Full := by
  have := h.strict
  refine ⟨fun x => Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  let r (n : ℕ) : ℝ := 1 / (n+1)
  choose N hN using fun i => Metric.cauchySeq_iff'.mp hu (r i) (by unfold r; positivity)
  choose V hV using fun i => l.cut_surj (u (N i))
  let f (i : ℕ) (U : X.Sub) := U.leak (V i) + (V i).leak U - G.ofReal (r i)
  have test i U : f i U ≤ₐ[2] 0 ↔ dist (l.cut U) (u (N i)) ≤ r i := by
    rw [← hV, ← sub_nonpos]
    exact ((((l.st_gap U (V i)).add (l.st_gap (V i) U)).sub
      (HasSt.of_up _)).le HasSt.zero).symm
  obtain ⟨U, hU⟩ := diagonal X f (by intro; unfold f; (rename_i p4_1 p4_2; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app
                                                         (Obj.Sub.legal_leak J) (legal_auto X J)) ‹Plot x›) (legal_auto (V p4_2) J))) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J) (legal_auto X J)) (legal_auto
                                                         (V p4_2) J)) ‹Plot x›))) (legal_auto (Scale.ofReal G (r p4_2)) J))) (by
    intro n
    obtain ⟨U, e⟩ := l.cut_surj (u ((Finset.Iic n).sup N))
    refine ⟨U, fun i hi => ?_⟩
    rw [test, e]
    exact (hN i _ (Finset.le_sup (Finset.mem_Iic.mpr hi))).le)
  refine ⟨l.cut U, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨i, hi⟩ : ∃ i, r i < ε / 2 := exists_nat_one_div_lt (by positivity)
  filter_upwards [eventually_ge_atTop (N i)] with n hn
  have hi' := (test i U).mp (hU i)
  linarith [dist_triangle (u n) (u (N i)) (l.cut U), dist_comm (u (N i)) (l.cut U), hN i n hn]

end Cold.Covers

theorem exists_cold (C : HX G κ) [C.FullStock] (X : C.Obj) :
    ∃ D : Stage, D.Full ∧ D.Bounded ∧ Nonempty (Cold C D) := by
  have : Nonempty C.Obj := ⟨X⟩
  obtain ⟨D, P, h⟩ := Cold.exists_cover C
  exact ⟨_, h.full, h.bounded, ⟨P⟩⟩

end OAI.NumberTheory.ShaFiniteness.RC
