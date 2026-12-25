-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Ticket
public import OAI.NumberTheory.EllipticRank.Engine.Generic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor
variable (H)

/-- Generic point of a ticket. -/
def generic (o : Obs G) (E : H.Ticket A) :=
  H.snap o (plug (sample E.g) ⋆ₑ E.x)

theorem generic_mem (E : H.Ticket A) : H.generic o E ∈ H.pts E o :=
  plays_mem E (H.ready_sample o E.ok).plays (H.silent_sample o E.ok)

theorem generic_test (E F : H.Ticket A) :
    H.generic o E ∈ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have h := (H.ready_sample o E.ok).plays.live E.good
  have v := H.valid_seed o E.ok
  have l := (E.x.onPlug (sample E.g)).mono (seed E.g).socket_in
  have t : v.tag h.good = E.into (sample E.g) :=
    Card.ext ((Board.jobs_only _).trans (seed_job _)) rfl
  rw [generic,snap_mem h,v.hit_iff (H.sense_eye _) h.good l,t,H.toll_into (H.sense_eye _)]

/-- Toll criterion for inclusion. Forward by generic point. Backward: membership
in `E` gives a socket solution; vanishing persists taking this particular socket
and strengthening to the ambient board, giving membership in `F`. -/
theorem pts_le (E F : H.Ticket A) :
    H.pts E o ≤ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have hr := H.sense_eye A
  refine ⟨fun l => (H.generic_test E F).mp (l (H.generic_mem E)),fun z p m => ?_⟩
  obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
  have h := w.plays.live E.good
  obtain ⟨D,v,l⟩ := w
  have loc := (E.on_into i).mono l
  rw [snap_mem h,v.hit_iff hr h.good loc.2]
  apply H.toll_shrink hr (E' := E.into i) (E := v.tag h.good)
    (g.knows v loc.1) rfl F
  rw [H.toll_into hr]; exact z

/-- Ticket length. -/
def dim (E : H.Ticket A) := H.width (H.eye A) E

theorem legal_dim : Legal (@dim _ _ _ _ H) := by
  change Legal (fun A (E : H.Ticket A) =>
    H.pay _ (E.ok_full (H.sense_eye A)) - H.pay _ E.ok)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              Plot.app
                (Plot.app (Scale.legal_sub J_1)
                  (Plot.app
                    (Plot.app (legal_pay H.toMarket J_1)
                      (Plot.app
                        (Plot.app
                          (Plot.app (Card.legal_full J_1)
                            (Plot.app (H.legal_port J_1)
                              (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                          ‹Plot x_1›)
                        (Plot.app (H.legal_eye J_1)
                          (Plot.app (Plot.asLegal ‹Plot x› J_1)
                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))
                    (plot_proof fun i => Card.ok_full (x_1 i) (H.sense_eye (x (ieval r i))))))
                (Plot.app
                  (Plot.app (legal_pay H.toMarket J_1)
                    (Plot.app
                      (Plot.app (Card.legal_g J_1)
                        (Plot.app (H.legal_port J_1)
                          (Plot.app (Plot.asLegal ‹Plot x› J_1)
                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                      ‹Plot x_1›))
                  (plot_proof fun i => (x_1 i).ok))

theorem detect (E F : H.Ticket A) (o : Obs G) (l : H.pts E ⊤ ≤ H.pts F ⊤) :
    H.dim E ≤ H.dim F ∧ H.pts E o ≤ H.pts F o ∧
    (H.pts F o ≤ H.pts E o ↔ o.Vanish (H.dim F - H.dim E)) := by
  rw [H.pts_le,vanish_top] at l
  have t := H.skew (H.sense_eye A) F E
  rw [l,sub_zero] at t
  unfold dim
  rw [H.pts_le,H.pts_le,l,t]
  exact ⟨sub_nonneg.mp (t ▸ H.toll_nonneg (H.sense_eye A) F E),by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Scale.R.val o.unit
                                                                   let q6 := Tropic.Step.zero q4
                                                                   have q10 := fun (q8 : Tropic.Good q4 false false q5) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5)
                                                                     (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o)) (Tropic.Step.of_zero q4 q5 true q8)
                                                                   have q12 := fun (q1 : ¬Obs.Vanish o 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v o.q) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q10 rfl :)
                                                                   exact Classical.byContradiction q12),Iff.rfl⟩
