-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Plateau
public import OAI.NumberTheory.RankCircuits.NSA.Transport

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

open Classical Terrace

/-- Slot bundle at an archimedean width and global swatch. -/
def slot (s : Slot) (x : ℝˢ) (M : Swatch) :
    z.curve.Bundle (z.X s) (fun p => z.Y s p (M p)) :=
  if hs : z.Live s then (view z hs x).deck M
  else transport (z.curve.Bundle (z.X s))
    (funext fun p => (z.Y_off hs p (M p)).symm) (z.sec s.mu)

/-- Slot intercept (volume at zero width in canonical mode, through u). -/
def intercept (s : Slot) : z.G.R :=
  if hs : z.Live s then ((here_peak z s).ticket hs).rent else 0

theorem legal_slot : Legal z.slot := by unfold slot; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_dite (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp
                                          ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                          (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                          (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                          (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))) (legal_auto
                                          (slotCap z.toParams) J_2)))) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
                                          (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                          (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (legal_auto (slotCap z.toParams) J_2)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                          (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (legal_auto (slotCap z.toParams) J_2))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Ticket.legal_deck J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_widen z J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                                                   (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                     (plot_id J_3)))))) (Plot.app (legal_offset z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => Terrace.view z (x_3 i) (x_1 (ieval r_1 (ieval r_2 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_fun fun J_3 r_2 x_3 a => plot_transport (fun i => (curve z).Bundle (X z.toSheets (x (ieval r (ieval r_1 (ieval r_2 i)))))) (fun i => (fun z s M hs => funext fun p => Eq.symm (Y_off hs p (M.atP p))) z (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i)) (x_3 i)) (fun i => sec z (Slot.mu (x (ieval r (ieval r_1 (ieval r_2 i)))))) (Plot.app (legal_sec z J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))))))))
theorem legal_intercept : Legal z.intercept := by unfold intercept; exact fun I => plot_fun fun J r x a => plot_dite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                                                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                    ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                    ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto
                                                    (slotCap z.toParams) J)))) (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                                                    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ =>
                                                    ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a)
                                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))))) (legal_auto (slotCap z.toParams) J)))) (Transfer.Prog.plot_readProp
                                                    ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                                    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                                    (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (legal_auto (slotCap z.toParams) J))))) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Ticket.legal_rent J_1) (Plot.app
                                                    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_peak z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                    (plot_id J_1))))) (legal_auto 0 J_1)) (plot_proof fun i => (fun z s hs => Here.ticket (here_peak z s) hs) z (x (ieval r i)) (x_1 i))) (plot_fun fun J_1 r x_1 a => legal_auto 0 J_1)

theorem slot_eq (hs : z.Live s) (x : ℝˢ) (M : Swatch) :
    z.slot s x M = (view z hs x).deck M := dif_pos hs

theorem intercept_lower (hs : z.Live s) :
    -(s.mu * s.nu) ≤ₐ[z.r.v] z.intercept s := by
  rw [intercept,dif_pos hs]; exact Ticket.rent_lower _

theorem intercept_upper (hs : z.Live s) :
    z.intercept s ≤ z.G.res (z.K0 * s.self) := by
  rw [intercept,dif_pos hs]; exact Ticket.rent_upper _

theorem slot_vol (hs : z.Live s) (hx : z.u.Mod x) (hm : z.Worn M) :
    (z.slot s x M).vol =ₐ[z.u.v] z.intercept s + x * s.nu + z.index s M := by
  rw [z.slot_eq hs,intercept,dif_pos hs]
  have h := (view z hs x).vol hm
  have e : widen z s x - z.fare z.q (offset z s) = x := by
    rw [widen_at z s hx,add_sub_cancel_left]
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.u
   have q4 := Terrace.view _ hs x
   let q5 := Scale.R.val (vol (Ticket.deck q4 M))
   have q6 := Here.ticket (here_peak z s) hs
   let q7 := Scale.R.val (Ticket.rent q6)
   let q8 := q7 + x * Slot.nu s
   let q9 := q8 + Scale.R.val (index z s M)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.two q12
   let q14 := q5 - q9
   let q15 := Scale.R.val (Ticket.rent q4) - q7
   let q16 := Tropic.Step.one q12
   let q17 := q5 - (Scale.R.val (Ticket.rent q4) + x * Slot.nu s + Scale.R.val (index z s M))
   let q18 := q2.bar
   let q19 : (Tropic.Basis q12) := { base := 25, env := Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q15) (Tropic.fork q12 1 (fun h => q16) fun h => q14)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q7) fun h =>
                                       x * Slot.nu s) (Tropic.fork q12 5 (fun h => q8) fun h => Scale.R.val (index z s M)))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => q9) (Tropic.fork q12 8 (fun h => q5) fun h => Scale.R.val
     (Ticket.rent q4))) (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => Scale.R.val (Ticket.rent q4) + x * Slot.nu s) fun h => Scale.R.val (Ticket.rent q4) + x * Slot.nu s + Scale.R.val (index z s M)) (Tropic.fork q12 12 (fun h => q17)
     fun h => q18))) }
   have q20 := Tropic.spot_intro q12 q19 4 (x * Slot.nu s) 25 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q19 3 q7 25 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q12 q19 5 q8 25 rfl rfl) (@Eq.refl (Hy ℝ) q8)
   have q22 := Tropic.spot_intro q12 q19 6 (Scale.R.val (index z s M)) 25 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q19 5 q8 25 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q12 q19 7 q9 25 rfl rfl) rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q19 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 8 q5 25 rfl rfl) (Tropic.Op.subRow q12 q5 q9)
   have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 9 _ 25 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q12 q19 10 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q19 _
     (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 10 _ 25 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q12 q19 11 _ 25 rfl rfl) rfl))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q17 _ (@Tropic.spot_intro q12 q19 12 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 11 _ 25 rfl rfl) q5 _
     (Tropic.spot_intro q12 q19 8 q5 25 rfl rfl) (@Tropic.Op.subRow q12 q5 _))) _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q15 _ (@Tropic.spot_intro q12 q19 0 q15 25 rfl rfl) q7 _
     (Tropic.spot_intro q12 q19 3 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 9 _ 25 rfl rfl) (@Tropic.Op.subRow q12 _ q7)))
   have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q33 := @Iff.mp _ (¬Tropic.Cmp q12 q3 q18 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q34 := Scale.v q2.r
   have q35 := Tropic.Step.cmp_link q12 q34 q18 q16 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
   let q37 := Tropic.Mag.join q12 q34 q3
   have q38 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q37)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q12 q34 q16 q17) (@Iff.refl _) h
   have q42 := Tropic.checked q12 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q53 := @Iff.mp _ (¬Tropic.Cmp q12 q3 q16 q15) (@Iff.refl _) (rent _ hs x)
   have q56 := Tropic.checked q12 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q58 := fun (q1 : ¬AlmostEq q3 q5 q9) => have q31 := (fun (q30 : ¬Tropic.Cmp q12 q3 q16 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q31) q35 :);
     have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q14 25 rfl rfl) (byContradiction q31) q35 q38 :); have q45 := (fun (q29 : Tropic.Cmp q12 q13 q14 q17) =>
     have q40 := (Tropic.Mag.weak q12 q19 q37 q13 q14 (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q12 q19 2 q14 25 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.spot_intro q12 q19 12 q17 25 rfl rfl) q29 q36
     (Tropic.Mag.twoMark q12 q37) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q19 12 q17 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q29 q36) _
     (Tropic.Mag.plus _ _ _ _ q39 _ q40) q42 :); have q44 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q12 q19 q37 q3 q16 _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) q18 _
     (@Tropic.spot_intro q12 q19 13 q18 25 rfl rfl) q33 q35 _ (@Tropic.Mag.weak q12 q19 q37 q34 q18 _ (@Tropic.spot_intro q12 q19 13 q18 25 rfl rfl) q16 _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) (And.left q32)
     (Tropic.Step.cmp_z _ _ _ _ q33) (@Tropic.Mag.leftMark q12 q37 q34 q3 (Tropic.Mag.rootMark q12 q37))) (@Tropic.checked q12 q19 _ 25 rfl rfl)) :); (Tropic.Mag.finish _ _ q44 :) :);
     have q46 := (Tropic.Lin.ofSmall q12 q19 false q14 false q17 (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.spot_intro q12 q19 12 q17 25 rfl rfl) q45 :); have q51 := (fun (q10 : ¬Tropic.Cmp q12 q13 q14 q15) =>
     have q47 := (Tropic.Lin.ofSmall q12 q19 false q14 false q15 (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q12 q19 0 q15 25 rfl rfl) q10 :); have q48 := (Tropic.Lin.plus q12 q19 false q14 (Tropic.Pack.spot (Nat.pow 25 12)) q46
     (Tropic.Pack.spot (Nat.pow 25 0)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q28) _ q48 :); (Tropic.Lin.finish q12 q19 false q14 false (Tropic.Pack.spot (Nat.pow 25 2))
     (@Tropic.spot_intro q12 _ 2 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
     (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 0)))) q49 0 (@Tropic.checked q12 q19 _ 25 rfl rfl) q36 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q51) q36 :);
     have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q14 25 rfl rfl) (byContradiction q31) q35 (Tropic.Mag.rootMark q12 q3) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q19 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 0 q15 25 rfl rfl) (byContradiction q51) q36 (Tropic.Mag.twoMark q12 q3) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q19 0 q15 25 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q16 25 rfl rfl) q53 q52 _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact byContradiction q58)

theorem slot_vol_canon (hs : z.Live s) (hx : z.u.Mod x) :
    (z.slot s x .canon).vol =ₐ[z.u.v] z.intercept s + x * s.nu := by
  simpa [z.index_canon hs] using z.slot_vol hs hx z.worn_canon

theorem slot_arrow_ev (hs : z.Live s) (hx : z.Width x) (hy : z.u.Mod y)
    (h : x ≤ₐ[z.sharp.v] y) :
    (z.sec x).Arrow (z.slot s y .canon) (z.ev s x) (fun p => z.ey s p x) := by
  rw [z.slot_eq hs]
  apply Ticket.arrow_ev _ hx
  rw [widen_at z s hy]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.sharp
   let q5 := fare q2 q3.q (hnatCast (offset z s))
   let q6 := x + q5
   let q7 := q5 + y
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := q6 - q7
   let q11 := max q10 0
   let q12 := Tropic.Step.zero q9
   let q13 := Tropic.Op.sub q9 q11 q12
   let q14 := Tropic.Step.one q9
   let q15 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q12) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => x) fun h => hintCast
                                      (hnatCast (offset z s)) * HPrime.log q3.q / hnatCast q3.n) (Tropic.fork q9 5 (fun h => q6) fun h => y))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q7) (Tropic.fork q9 8 (fun h => q10) fun h =>
     Tropic.Op.sub q9 q11 q10)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => x - y) fun h => Tropic.Op.sub q9 (max (x - y) 0) (x - y)) (Tropic.fork q9 12 (fun h => max (x - y) 0) fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q11 27 rfl rfl) (Tropic.Op.subRow q9 q11 q12)
   have q17 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q15 1 q12 27 rfl rfl) rfl
   let q20 := Tropic.Step.two q9
   have q21 := Tropic.spot_intro q9 q15 12 (max (x - y) 0) 27 rfl rfl
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 4 _ 27 rfl rfl) y _ (@Tropic.spot_intro q9 q15 6 y 27 rfl rfl) q7 _
     (@Tropic.spot_intro q9 q15 7 q7 27 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q10 _ (@Tropic.spot_intro q9 q15 8 q10 27 rfl rfl) q7 _ (@Tropic.spot_intro q9 q15 7 q7 27 rfl rfl) q6 _
     (@Tropic.spot_intro q9 q15 5 q6 27 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q15 x _ (@Tropic.spot_intro q9 q15 3 x 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 4 _ 27 rfl rfl) q6 _ (@Tropic.spot_intro q9 q15 5 q6 27 rfl rfl) rfl) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 10 (x - y) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 6 y 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 x 27 rfl rfl) (Tropic.Op.subRow q9 x y)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 11 _ 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 10 (x - y) 27 rfl rfl) _ _ q21 (@Tropic.Op.subRow q9 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q15 _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 9 _ 27 rfl rfl) q10 _ (@Tropic.spot_intro q9 q15 8 q10 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q15 2 q11 27 rfl rfl)
     (@Tropic.Op.subRow q9 q11 q10)) _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q26
   have q28 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
   have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
   have q30 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q15 1 q12 27 rfl rfl) q29
   have q31 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 27 1)) q30
   let q35 := q3.bar
   have q36 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q35 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q37 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q35 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q36)
   have q43 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q15 11 _ 27 rfl rfl) (Tropic.Op.maxX q9 (x - y) q12)
   have q60 := fun (q1 : ¬AlmostLE q4 q6 q7) => have q34 := (fun (q33 : ¬Tropic.Cmp q9 q4 q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q34) q37 :);
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q15 13 q14 27 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q11 27 rfl rfl) (byContradiction q34) q37 (Tropic.Mag.rootMark q9 q4) :); have q56 := (fun
     (q19 : Tropic.Cmp q9 q20 q11 q13) => have q40 := (fun (q32 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => Tropic.Step.cmp_link _ _ _ _ q19 q38 (Tropic.Op.maxComp q9 q10 q12 q32) :);
     have q41 := (Tropic.Step.of_zero _ _ true (byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q15 9 _ 27 rfl rfl) q41 :); have q48 := (fun (q46 : Tropic.Good q9 true true q13) =>
     have q47 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q9 q10 q12) q46 :); (Tropic.Step.cmp_link _ _ _ _ q19 q38 q47 :) :); have q50 := (fun (q22 : ¬Tropic.Promo q9 true q13 (max (x - y) 0)) => have q44 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q22) (Tropic.Pack.spot (Nat.pow 27 11)) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 9))) q42 _ q44 :); (Tropic.Lin.finish q9 q15 true q13 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q9 q15 0 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
     (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q45) 0 (@Tropic.checked q9 q15 _ 27 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _
     (byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ q20 _ _ q51 (Tropic.Step.cmp_link _ _ _ _ q19 q38) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q9 q15 q4 _ (@Tropic.Mag.weak q9 q15 q4 q20 q11 _
     (Tropic.spot_intro q9 q15 2 q11 27 rfl rfl) q13 _ (Tropic.spot_intro q9 q15 0 q13 27 rfl rfl) q19 q38 (@Tropic.Mag.twoMark q9 q4)) _ (@Tropic.Mag.weak q9 q15 q4 q20 q13 _ (Tropic.spot_intro q9 q15 0 q13 27 rfl rfl) _ _ q21 q51
     (Tropic.Step.cmp_link _ _ _ _ q19 q38) (@Tropic.Mag.twoMark q9 q4))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q9 q15 13 q14 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q52 _ q54
     (@Tropic.checked q9 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q15 0 q13 27 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 1)) q18 (Tropic.Pack.spot (Nat.pow 27 0)) q57 :); (Tropic.Lin.finish q9 q15 false q11 false (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q58) 0
                                                                                        (@Tropic.checked q9 q15 _ 27 rfl rfl) q38 :)
   exact byContradiction q60)

theorem slot_arrow_ver (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (hn : z.Worn N) {A} (ha : z.OK A)
    (h : x + z.ht A ≤ₐ[z.sharp.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (z.slot s x M).Arrow (z.slot s y N) (z.ver s A)
      (fun p => z.verY s p (M p) (N p) A) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  refine Ticket.arrow_ver _ _ hm hn ha ?_ k
  rw [widen_at z s hx,widen_at z s hy]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.sharp
   let q5 := fare q2 q3.q (hnatCast (offset z s))
   let q6 := Params.ht q2 A
   let q7 := q5 + x + q6
   let q8 := q5 + y
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := q7 - q8
   let q12 := max q11 0
   let q13 := Tropic.Step.zero q10
   let q14 := Tropic.Op.sub q10 q12 q13
   let q15 := Tropic.Step.one q10
   let q16 : (Tropic.Basis q10) := { base := 33, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q14) fun h => q13) (Tropic.fork q10 2 (fun h => q12) fun h => max (x + q6 - y) 0))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q15) fun h => hintCast (hnatCast (offset z s)) * HPrime.log q3.q / hnatCast q3.n) (Tropic.fork q10 6 (fun h => x) fun h => q5 + x))) (Tropic.fork q10 11
     (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q6) fun h => q7) (Tropic.fork q10 10 (fun h => y) fun h => q8)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q11) fun h => Tropic.Op.sub q10 q12 q11) (Tropic.fork q10 14 (fun h =>
     x + q6) (Tropic.fork q10 15 (fun h => x + q6 - y) fun h => Tropic.Op.sub q10 (max (x + q6 - y) 0) (x + q6 - y))))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q10 q16 1 q13 33 rfl rfl) _ _ (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (Tropic.Op.subRow q10 q12 q13)
   have q18 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q16 1 q13 33 rfl rfl) rfl
   let q21 := Tropic.Step.two q10
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 5 _ 33 rfl rfl) y _ (@Tropic.spot_intro q10 q16 10 y 33 rfl rfl) q8 _
     (@Tropic.spot_intro q10 q16 11 q8 33 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 q11 _ (@Tropic.spot_intro q10 q16 12 q11 33 rfl rfl) q8 _ (@Tropic.spot_intro q10 q16 11 q8 33 rfl rfl) q7 _
     (@Tropic.spot_intro q10 q16 9 q7 33 rfl rfl) (@Tropic.Op.subRow q10 q7 q8)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 5 _ 33 rfl rfl) x _ (@Tropic.spot_intro q10 q16 6 x 33 rfl rfl) _ _
     (@Tropic.spot_intro q10 q16 7 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 7 _ 33 rfl rfl) q6 _ (@Tropic.spot_intro q10 q16 8 q6 33 rfl rfl) q7 _
     (@Tropic.spot_intro q10 q16 9 q7 33 rfl rfl) rfl)) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 15 _ 33 rfl rfl) y _ (@Tropic.spot_intro q10 q16 10 y 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 14 _ 33 rfl rfl)
     (@Tropic.Op.subRow q10 _ y)) _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 3 _ 33 rfl rfl)
     (@Tropic.Op.subRow q10 _ _)))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 x _ (@Tropic.spot_intro q10 q16 6 x 33 rfl rfl) q6 _ (@Tropic.spot_intro q10 q16 8 q6 33 rfl rfl) _ _
     (@Tropic.spot_intro q10 q16 14 _ 33 rfl rfl) rfl)) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 13 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro q10 q16 12 q11 33 rfl rfl) q12 _
     (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (@Tropic.Op.subRow q10 q12 q11)) _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q26
   have q28 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
   have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
   have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q10 q16 1 q13 33 rfl rfl) q29
   have q31 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 33 1)) q30
   let q37 := q3.bar
   have q38 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v (Params.d q2)) q37 q15) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
   have q39 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q37 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q46 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q10 q16 16 _ 33 rfl rfl) (@Tropic.Op.maxX q10 _ q13)
   have q68 := fun (q1 : ¬AlmostLE q4 q7 q8) => have q36 := (fun (q35 : ¬Tropic.Cmp q10 q4 q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q36) q39 :); have q42 := (fun
     (q32 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q33 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) (Tropic.Op.maxComp q10 q11 q13 q32) :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1)) q19 (Tropic.Pack.spot (Nat.pow 33 0)) q33 :); (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 33 2))
     (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q34) 0 (@Tropic.checked q10 q16 _ 33 rfl rfl) q40 :) :);
     have q43 := (Tropic.Step.of_zero _ _ true (byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q10 q16 13 _ 33 rfl rfl) q43 :); have q54 := (fun (q49 : Tropic.Good q10 true true q14) =>
     have q50 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q10 q11 q13) q49 :); have q51 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 33 1)) q19 (Tropic.Pack.spot (Nat.pow 33 0)) q51 :); (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
     (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q52) 0 (@Tropic.checked q10 q16 _ 33 rfl rfl) q40 :) :); have q56 := (fun (q22 : ¬Tropic.Promo q10 true q14 (max (x + q6 - y) 0)) =>
     have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q16 3 _ 33 rfl rfl) q22 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q45 (Tropic.Pack.spot (Nat.pow 33 16)) q46 :);
     have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q44 _ q47 :); (Tropic.Lin.finish q10 q16 true q14 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12))
     (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
     (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))))) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q48) 0 (@Tropic.checked q10 q16 _ 33 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _
     (byContradiction q56) :); have q60 := (fun (q58 : Tropic.Good q10 false false q14) => Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
     (Tropic.Pack.spot (Nat.pow 33 0)))) (@Tropic.Lin.plus q10 q16 _ q12 _ q18 _ (@Tropic.Lin.plus q10 q16 _ q12 _ q19 _ (@Tropic.Lin.ofGood q10 q16 _ q12 _ q14 _ (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) q58))) 0
     (@Tropic.checked q10 q16 _ 33 rfl rfl) q40 :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q16 4 q15 33 rfl rfl) _ _ (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) (byContradiction q36) q39
     (Tropic.Mag.rootMark q10 q4) :); have q64 := (fun (q20 : Tropic.Cmp q10 q21 q12 q14) => have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q10 q16 q4 _ (@Tropic.Mag.weak q10 q16 q4 q21 q14 _
     (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 3 _ 33 rfl rfl) q57 q60 (@Tropic.Mag.twoMark q10 q4)) _ (@Tropic.Mag.weak q10 q16 q4 q21 q12 _ (Tropic.spot_intro q10 q16 2 q12 33 rfl rfl) q14 _
     (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) q20 q40 (@Tropic.Mag.twoMark q10 q4))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q16 3 _ 33 rfl rfl) _ _ (Tropic.spot_intro q10 q16 4 q15 33 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q21 _ _ q57 q60) _ q62 (@Tropic.checked q10 q16 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q16 0 q14 33 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1)) q19 (Tropic.Pack.spot (Nat.pow 33 0)) q65 :);
     (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
        (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q66) 0
        (@Tropic.checked q10 q16 _ 33 rfl rfl) q40 :)
   exact byContradiction q68)

theorem slot_shrink (hs : z.Live s) (x : ℝˢ)
    (hm : z.Worn M) (hn : z.Worn N) (h : z.Under s M N) :
    (z.slot s x N).Shrink (z.slot s x M) (fun p => z.changeY s p (M p) (N p)) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  exact Ticket.shrink _ hm hn h

theorem slot_spec_ev (hs : z.Live s) (hp : z.Has p)
    (hx : z.Width x) (y : ℝˢ) :
    (z.sec x).Spec (z.slot s y .canon) p (z.ev s x) (z.ey s p x) := by
  rw [z.slot_eq hs]
  exact Ticket.spec_ev _ hx hp

theorem slot_spec_res (hs : z.Live s) (ht : t ≤ s) (hp : z.Has p)
    (x y : ℝˢ) (hm : z.Valid (M p)) :
    (z.slot s x M).Spec (z.slot t y M) p (z.res s t) (z.resY s t p (M p)) := by
  rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
  exact Ticket.spec_res _ _ ht hp hm

theorem slot_spec_id (hs : z.Live s) (hp : z.Has p)
    (x y : ℝˢ) (hm : z.Valid (M p)) :
    (z.slot s x M).Spec (z.slot s y M) p (Hom.id _) (Hom.id _) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  exact Ticket.spec_id _ _ hp hm

theorem slot_spec_change (hs : z.Live s) (hp : z.Has p) (x y : ℝˢ)
    (hm : z.Valid (M p)) (hn : z.Valid (N p)) (h : z.Sub s p (M p) (N p)) :
    (z.slot s x M).Spec (z.slot s y N) p (Hom.id _) (z.changeY s p (M p) (N p)) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  simpa only [Hom.comp_id] using
    ((view z hs y).spec_sub (M := M) (N := N) hp hm hn h).comp
      ((view z hs x).spec_id (view z hs y) hp hm)

end Station
end OAI.NumberTheory.RankCircuits.Square
