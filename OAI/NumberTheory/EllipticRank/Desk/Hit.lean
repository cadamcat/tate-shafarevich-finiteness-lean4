-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Threshold
public import OAI.NumberTheory.EllipticRank.Flux.Target
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.EllipticRank.Desk.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

lemma extend_inf (Y V) : z.extend (Y ⊓ V) = z.extend Y ⊓ z.extend V := by
  have ee : z.enter (Y ⊓ V) = z.enter Y ⊓ z.enter V := Relay.send_inf ..
  unfold extend Marquee.spread
  rw [ee, ←Obj.Sub.zone_inf, ←Hom.image_inf_preimage,
    z.lit.digits_inj.preimage_image]
  congr 2
  have : z.M.G.Small (HFin z.lit.W) := Scale.small_hFin z.lit.canopy.mod
  exact Obj.Sub.pi_inf (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V (M z).toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto (enter z Y) J)
    (hV := by exact fun I => plot_fun fun J r x a => legal_auto (enter z V) J) (A := fun _ : HFin z.lit.W => z.M.V 1) (U := fun _ => z.enter Y) (V := fun _ => z.enter V)

attribute [local implicit_reducible] Span.sheets
section
open Obj
variable {p : Plates true} [Rooted p] (b : Span p)
variable {U V : p.C.Zone p.w}

lemma reb_v : b.sheets.v 1 = (b.U ⊓ p.v 1) ⊔ b.L := by
  change _ ⊓ p.v (min p.ledge (max 0 1)) ⊔ _ = _
  rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q5 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1)) => have q4 := (Tropic.Step.sign_cover q3 (Tropic.Step.one q3) q1 :); (Tropic.Step.pos_one _ q4 :)
                        exact Classical.byContradiction q5)), min_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := Params.ledge p.toParams
                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                let q5 := Tropic.Step.one q4
                                                                                let q6 := Tropic.Op.sub q4 q5 q2
                                                                                have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                  Tropic.Op.sub q4 q2 q5) }) 0 q6 9 rfl rfl
                                                                                have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                  Tropic.Op.sub q4 q2 q5) }) 1 q2 9 rfl rfl
                                                                                have q9 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                  Tropic.Op.sub q4 q2 q5) }) 2 q5 9 rfl rfl
                                                                                have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 q5 q2)
                                                                                have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q5 _ q9 q2 _ q8 (@Tropic.Op.subRow q4 q2 q5))
                                                                                have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                                                                have q15 := fun (q13 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 q5)) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q4 q5 q2) (@And.left _ _
                                                                                  (@Params.ledge_gaps _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 q5) (@Tropic.Step.sign_cover q4 _ q13))
                                                                                have q16 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                  Tropic.Op.sub q4 q2 q5) }) 3 (Tropic.Op.sub q4 q2 q5) 9 rfl rfl
                                                                                have q17 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 (Classical.byContradiction q15)
                                                                                have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q12) (Tropic.Pack.spot (Nat.pow 9 3)) q17
                                                                                have q23 := fun (q1 : ¬1 ≤ q2) => have q21 := (fun (q19 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 q2) q19) :);
                                                                                  (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                     Tropic.Op.sub q4 q2 q5) }) true q6 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                                                                     (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q18 0 (@Tropic.checked q4 _ _ 9 rfl rfl) q21 :)
                                                                                exact Classical.byContradiction q23))]

lemma reb_restrict_lo : b.sheets.restrict b.L 1 = ⊥ :=
  Sub.zone_injective (by rw [b.sheets.zone_restrict_of (U := b.L) le_rfl]; exact inf_eq_left.mpr (b.sheets.V 1).le)

lemma reb_restrict_hi : b.sheets.restrict b.U 1 = ⊤ :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of b.le, inf_eq_right.mpr ?_]
    · rfl
    · rw [reb_v]; exact sup_le inf_le_left b.le)

lemma reb_restrict_inf (h : b.L ≤ U) (k : b.L ≤ V) :
    b.sheets.restrict (U ⊓ V) 1 = b.sheets.restrict U 1 ⊓ b.sheets.restrict V 1 :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of (le_inf h k),Sub.zone_inf,

      b.sheets.zone_restrict_of h,b.sheets.zone_restrict_of k,inf_inf_inf_comm U (b.sheets.v 1),inf_idem])

/-- Between span endpoints, length of a restriction to rebased unit tape is given by
difference of masses in original tape. -/
lemma reb_restrict_dim (h : b.L ≤ U) (k : U ≤ b.U) :
    (b.sheets.restrict U 1).dim = p.mass U - p.mass b.L := by
  unfold Sheets.mass Sub.dim
  rw [b.sheets.zone_restrict_of h,p.toSheets.zone_restrict,p.toSheets.zone_restrict,reb_v]
  change (U ⊓ (_ ⊔ b.L)).dim - b.L.dim = _
  rw [inf_comm U,sup_comm _ b.L, sup_inf_assoc_of_le _ h,
    inf_comm b.U, inf_assoc,inf_eq_right.mpr k,inf_comm (p.v 1)]
  have e := b.L.dim_inf_add_sup (U ⊓ p.v 1)
  rw [←inf_assoc,inf_eq_left.mpr h] at e
  linarith

lemma reb_dim : (b.sheets.V 1).dim = b.amount := by
  rw [←Sub.dim_top, ←reb_restrict_hi, reb_restrict_dim b b.le le_rfl]; rfl

end

open OAI.NumberTheory.RankCircuits.XTR

/-- A successful consultation of Flux. -/
structure Hit (p : Concert) where
  t : Template z.H.C
  reads : Reads p t
  room : z.total.Sector
  lower : z.ask.Sync room.lo
  upper : z.ask.Sync room.hi
  size : 1 ≤ room.obj.dim
  pay : ∀ j, z.ask.price j room.hi - z.ask.price j room.lo ≤ 10 * z.ask.target j * room.obj.dim
  x : t.N → room.obj.Sub
  legal : Legal x
  sync (i) : z.ask.Sync (room.up (t.emit x i))
  cheap : t.penalty x ≤ room.obj.dim / 100


/-- The flux answer applied to a readable template. -/
lemma hit (music : SheetMusic) (sat : ∀ t, z.ask.Answer t) (p : Concert) :
    Nonempty (z.Hit p) := by
  obtain ⟨t,r⟩ := music (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := (H z).toSettings
                             let q3 := q2.G
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Q 300000000
                             let q8 := Tropic.Step.zero q6
                             have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                             let q11 := Tropic.Step.one q6
                             have q12 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q11 (@And.right _ _ (@QS_cmp _)) q10
                             have q13 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                             let q14 := Ej 0
                             have q15 := @Iff.mp _ (¬Tropic.Cmp q6 q14 (Ej 50) q11) (@Iff.refl _) q13
                             let q16 := Scale.v (EjS 50)
                             let q17 := Tropic.Step.cost q6 q16
                             let q18 := Scale.v q3
                             let q19 := Slack 0
                             let q20 := Q 510000000
                             let q21 := Slack 600000000
                             let q22 := Tropic.Op.sub q6 q21 q19
                             let q23 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => Tropic.Step.cost q6 q18) (Tropic.fork q6 2 (fun h => q18)
                                                                fun h => q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Ej 50) (Tropic.fork q6 6 (fun h => Scale.v receipt) fun h => q19))) (Tropic.fork q6 11
                               (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q14) fun h => q14) (Tropic.fork q6 10 (fun h => q20) fun h => q22)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 q18 q16)
                               fun h => Tropic.Op.sub q6 q14 q20) (Tropic.fork q6 14 (fun h => q21) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q19 q20) fun h => Tropic.Step.cost q6 q21)))) }
                             have q24 := Tropic.spot_intro q6 q23 1 (Tropic.Step.cost q6 q18) 15 rfl rfl
                             have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q18) q21)
                             have q26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                             have q27 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                             have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q18 q11) (@Iff.refl _) (And.right (And.right q27))
                             let q29 := Tropic.Step.two q6
                             have q30 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q18) q21)
                             have q31 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_z _ _ _ _ q28) q30
                             have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q26) _ q31
                             have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl)
                             have q35 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q34)
                             have q38 := fun (q36 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                             have q43 := fun (q33 : Tropic.Cmp q6 q29 q17 q11) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) q33 q38
                               (Tropic.Mag.twoMark q6 q14) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q23 0 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q6 q23 _ 15 rfl rfl) :);
                               have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 5 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q40 :);
                               have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 5 (Ej 50) 15 rfl rfl) q15 q12 _ q41 (@Tropic.checked q6 q23 _ 15 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q42 :)
                             have q44 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q23 0 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) (Tropic.Step.cost_ub _ _ q43) q38 q30
                             have q47 := Tropic.Lin.ofGood _ _ false q16 true _ _ (@Tropic.spot_intro q6 q23 12 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q18 q16) rfl)
                             have q51 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 12 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) q18 _
                               (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) (@Tropic.Op.subRow q6 q18 q16)))
                             have q53 := Tropic.spot_intro q6 q23 12 (Tropic.Op.sub q6 q18 q16) 15 rfl rfl
                             have q54 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q18 q16)) (Tropic.Op.eqSub q6 q18 q16) rfl
                             have q57 := fun (q50 : ¬Tropic.Cmp q6 q29 q18 q16) => have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) q50 :); have q55 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.spot (Nat.pow 15 3)) q52 (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q53 q54) :);
                               (Tropic.Lin.finish q6 q23 false q18 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 12))))
                                  (Tropic.Lin.plus _ _ _ _ _ q51 _ q55) 0 (@Tropic.checked q6 q23 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q28) :)
                             have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q28)
                             have q60 := fun (q45 : ¬Tropic.Cmp q6 q29 q16 q18) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) q45 :); have q48 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.spot (Nat.pow 15 2)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q23 _ q16 _ (@Tropic.Lin.radd q6 q23 _ _
                               (@Tropic.spot_intro q6 q23 12 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) (@Tropic.Op.subRow q6 q18 q16))) _ q48 :);
                               (Tropic.Lin.finish q6 q23 false q16 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                                  (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) q49 0
                                  (@Tropic.checked q6 q23 _ 15 rfl rfl) q58 :)
                             have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 2 q18 15 rfl rfl) (Classical.byContradiction q60) q58 q30
                             have q62 := Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q44 _ q61)
                             have q63 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 15 rfl rfl) _ q62 (@Tropic.checked q6 q23 _ 15 rfl rfl)
                             have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 5 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q15) q63
                             have q65 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                             have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 5 (Ej 50) 15 rfl rfl) q15 q12 _ q64 q65
                             have q67 := Tropic.spot_intro q6 q23 6 (Scale.v receipt) 15 rfl rfl
                             have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 13 _ 15 rfl rfl) q20 _ (@Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q14 _
                               (Tropic.spot_intro q6 q23 9 q14 15 rfl rfl) (@Tropic.Op.subRow q6 q14 q20))) _ (@Tropic.Lin.rzPlus q6 q23 _ (@Tropic.Lin.radd q6 q23 q22 _ (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) q19 _
                               (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) q21 _ (@Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) (@Tropic.Op.subRow q6 q21 q19)) _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 15 _ 15 rfl rfl) q20 _
                               (@Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) (@Tropic.Op.subRow q6 q19 q20)))
                             have q73 := fun (q71 : ¬Tropic.Good q6 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q8 q21) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q71)
                             have q74 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) (Classical.byContradiction q73)
                             have q75 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q70) (Tropic.Pack.spot (Nat.pow 15 14)) q74
                             have q77 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q14 q20)) (Tropic.Op.eqSub q6 q14 q20) (And.left (And.right (Ej_trigger 0)))
                             have q78 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q6 q23 13 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q77)
                             have q79 := And.right (And.right (And.right (Slack_growth 0)))
                             have q80 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q19 q20)) (Tropic.Op.eqSub q6 q19 q20) q79
                             have q81 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q6 q23 15 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q80)
                             have q82 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 13)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q81
                             have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 q22 _ (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) q21 _
                               (Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) (@Tropic.Op.subRow q6 q21 q19))) _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 15 _ 15 rfl rfl) q20 _
                               (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) (@Tropic.Op.subRow q6 q19 q20)))
                             have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q23 16 _ 15 rfl rfl) (Tropic.Mag.rootMark q6 q21)
                             have q89 := Tropic.Mag.ofUnit _ _ q21 _ q34
                             have q92 := fun (q90 : Tropic.Good q6 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q8 q21) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q21 true q90)
                             have q93 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 16 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q21) q92 (Tropic.Mag.twoMark q6 q21)
                             have q99 := fun (q94 : ¬Tropic.Cmp q6 q29 q19 q20) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (@Tropic.Lin.ofGood q6 q23 _ q19 _ _ _ (@Tropic.spot_intro q6 q23 15 _ 15 rfl rfl)
                               (Tropic.Step.of_zero _ _ true q80)) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q23 _ q19 _ (@Tropic.Lin.radd q6 q23 _ _ (@Tropic.spot_intro q6 q23 15 _ 15 rfl rfl) q20 _
                               (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) (@Tropic.Op.subRow q6 q19 q20))) _ q96 :);
                               (Tropic.Lin.finish q6 q23 true q19 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15))
                                  (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 15 15))))) q97 0 (@Tropic.checked q6 q23 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q8 q19) (@And.left _ _ (Slack_growth 0))) :)
                             have q100 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                             have q101 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q19 q11) (@Iff.refl _) (Slack_gap q100)
                             have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q101)
                               (Tropic.Mag.twoMark q6 q21)
                             have q103 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                             have q104 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q20 q11) (@Iff.refl _) (Q_gap q103)
                             have q108 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))))) 15 rfl rfl
                             have q110 := fun (q87 : Tropic.Cmp q6 q29 q20 q21) => have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) q87
                               (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q6 q21) :); have q106 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q102 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.plus _ _ _ _ q89 _ q88) _ q106 :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) q101 q12 _ q107 q108 :);
                               (Tropic.Mag.finish _ _ q109 :)
                             have q111 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q23 14 q21 15 rfl rfl) q110
                             have q112 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q111
                             have q114 := Tropic.spot_intro q6 q23 15 (Tropic.Op.sub q6 q19 q20) 15 rfl rfl
                             have q115 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q114 (Tropic.Step.of_zero _ _ false q80)
                             have q118 := fun (q85 : ¬Tropic.Cmp q6 q29 q20 q22) => have q113 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) q85 :); have q116 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.spot (Nat.pow 15 11)) q113 (Tropic.Pack.spot (Nat.pow 15 15)) q115 :);
                               (Tropic.Lin.finish q6 q23 true q20 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 0 (@Tropic.checked q6 q23 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q8 q20)
                               (@And.left _ _ (@Q_large _))) :)
                             have q119 := And.left (And.right (And.right (Slack_growth 600000000)))
                             have q120 := @Iff.mp _ (Tropic.Good q6 true true q22) (Tropic.Op.leSub q6 q21 q19) q119
                             have q122 := fun (q84 : Tropic.Good q6 true false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Step.sign_zero _ _ q84 q120)
                             have q124 := fun (q69 : ¬Tropic.Promo q6 true q22 q14) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 9 q14 15 rfl rfl) q69 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 9))) q76 _ q82 :); (Tropic.Lin.finish q6 q23 true q22 false (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 10)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11))
                                                                                   (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.spot (Nat.pow 15 14)))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 15 15)))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q83) 0 (@Tropic.checked q6 q23 _ 15 rfl rfl) q122 :)
                             have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                             have q126 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) (Tropic.Step.cmp_z _ _ _ _ q104)
                             have q127 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q23 9 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q23 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_link _ q29 _ _ q125 q126) q30
                             have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q23 _ q14 _ (@Tropic.spot_intro q6 q23 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ q14 q18 (Tropic.Mag.leftMark _ _ _ _ q25))) _ q127
                             have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q23 _ _ q34) _ q128
                             have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.weak q6 q23 _ q29 q19 _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl)
                               (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q101) q30) _ (@Tropic.Mag.plus q6 q23 _ _ (@Tropic.Mag.weak q6 q23 _ q29 q20 _ (Tropic.spot_intro q6 q23 10 q20 15 rfl rfl) q22 _
                               (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) (Classical.byContradiction q118) (Tropic.Step.cmp_z _ _ _ _ q104) q30) _ (@Tropic.Mag.weak q6 q23 _ q29 q22 _ (Tropic.spot_intro q6 q23 11 q22 15 rfl rfl) q14 _
                               (Tropic.spot_intro q6 q23 9 q14 15 rfl rfl) q125 q126 q30)))
                             have q131 := Tropic.checked q6 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))))) 15 rfl rfl
                             have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q23 7 q19 15 rfl rfl) q101 q12 _ q130 q131
                             have q134 := fun (q1 : ¬receipt ≤ q3) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) _ _ q67 q1 q12 _ (@Tropic.Mag.weak q6 q23 _ q21 _ _ q67 q11 _
                               (Tropic.spot_intro q6 q23 4 q11 15 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_z q6 q18 _ q11 q1) (@Tropic.Mag.rightMark q6 _ _ q21 q25)) (@Tropic.checked q6 q23 _ 15 rfl rfl) :);
                               have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q68) q132 :); (Tropic.Mag.finish _ _ q133 :)
                             exact Classical.byContradiction q134)) z.H.C p
  obtain ⟨s,x,l,h,a,b,c,d,e⟩ := sat t
  exact ⟨⟨t,r,s,l,h,b,a,x,c,d,e⟩⟩

namespace Hit
variable {z} {p : Concert} (d : z.Hit p)

/-- The resulting rebasing span. -/
abbrev b : Span z.M := z.span d.lower d.upper d.room.le

lemma mint : d.b.Mint z.sheet :=
  z.mint _ _ _ (d.room.dim_obj ▸ d.size)
    (fun j => d.room.dim_obj ▸ d.pay j)

/-- Transfer sector cuts into the span. -/
abbrev pass (U : d.room.obj.Sub) := z.extend (d.room.up U)
/-- Pass all emits. -/
abbrev menu (i : d.t.N) := d.pass (d.t.emit d.x i)

lemma legal_menu : Legal d.menu := by unfold menu pass; exact fun I => plot_fun fun J r x a => Plot.app (legal_extend z J) (Plot.app (Plot.app (Plot.app (Obj.Sector.legal_up J) (legal_auto (total z) J)) (legal_auto d.room J)) (Plot.app
  (Plot.app (Plot.app (d.t.legal_emit J) (legal_auto (Obj.Sector.obj d.room) J)) (d.legal J)) ‹Plot x›))

lemma pass_mono : Monotone d.pass := fun _ _ h => z.extend_mono (d.room.up_le_up.mpr h)

lemma low (U) : d.b.L ≤ d.pass U := z.extend_mono (d.room.lo_le U)
lemma high (U) : d.pass U ≤ d.b.U := z.extend_mono (d.room.le_hi U)

lemma amountCarry : Carry d.room.obj.dim d.b.amount := by
  rw [d.room.dim_obj]; exact z.amount_carry d.lower d.upper d.room.le

lemma grid : d.b.Grid z.lit.grid := z.grid_span d.lower d.upper d.room.le

variable [Rooted z.M]

/-- Seat sector cuts in the rebased unit tape. -/
abbrev seat (U) := d.b.sheets.restrict (d.pass U) 1

lemma seat_bot : d.seat ⊥ = ⊥ := reb_restrict_lo d.b
lemma seat_top : d.seat ⊤ = ⊤ := reb_restrict_hi d.b
lemma seat_mono : Monotone d.seat := fun _ _ h => d.b.sheets.restrict_mono (d.pass_mono h) _

lemma seat_inf (U V) : d.seat (U ⊓ V) = d.seat U ⊓ d.seat V := by
  rw [seat,pass,d.room.up_inf,z.extend_inf]
  exact reb_restrict_inf d.b (d.low _) (d.low _)

/-- Lengths of sector cuts survive seating (through middle precision). -/
lemma seat_dim (U : d.room.obj.Sub) : Carry U.dim (d.seat U).dim := by
  rw [seat,reb_restrict_dim d.b (d.low _) (d.high _),
    ←add_sub_cancel_right U.dim d.room.lo.dim,←d.room.dim_up]
  exact (z.dim_extend _).sub (z.dim_extend _)

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
