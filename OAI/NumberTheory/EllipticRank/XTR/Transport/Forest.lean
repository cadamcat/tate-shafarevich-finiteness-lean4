-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Spell
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Paths

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {v} {x a : V.Sector}

def Bound (v : Vertical D V O) (x) := v.south ≤ x ∧ x ≤ v.north
theorem bound_tight (h : v.Tight x) : v.Bound x := ⟨h.1,h.2.1⟩

theorem Move.bound {tokens : V.Sector → Prop} {d}
    (m : Move tokens x d a) (bx : v.Bound x) (bt : ∀ a, tokens a → v.Bound a) :
    v.Bound a := by
  induction m with
  | read => exact bx
  | token h => exact bt _ h
  | inf _ _ i j => exact ⟨le_inf i.1 j.1,inf_le_left.trans i.2⟩
  | sup _ _ i j => exact ⟨i.1.trans le_sup_left,sup_le i.2 j.2⟩

variable (v) {J : NSA.Obj.{0}}

def trim (x) := x ⊓ v.north ⊔ v.south
theorem legal_trim : Legal v.trim := by unfold trim; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_sup J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) ‹Plot x›)
                                          (legal_auto v.north J))) (legal_auto v.south J)
theorem bound_trim (x) : v.Bound (v.trim x) :=
  ⟨le_sup_right,sup_le inf_le_right v.ord⟩
theorem trim_of {x} (hx : v.Bound x) : v.trim x = x := by
  rw [trim,inf_eq_left.mpr hx.2,sup_eq_left.mpr hx.1]

/-- An inventory with room for iterated shallow moves. -/
structure Forest (tile : J → V.Sector) where
  I : NSA.Obj.{0}
  [test : Testable I]
  time : I → ℕˢ
  ltLeg : Legal time
  ltCap (i) : time i ≤ iterCap
  y : I → V.Sector
  leg : Legal y
  safe (i) : v.Bound (y i)
  root (j) : ∃ i, time i = 0 ∧ y i = tile j
  step (i) (h : time i < iterCap) (a)
    (m : Move (· ∈ Set.range tile) (y i) 5 a) :
    ∃ u, time u = time i + 1 ∧ y u = a

attribute [instance] Forest.test
-- legal projections at a fixed forest; use local facts when needed.

theorem forest (idc : V.IDC iterCap) [shelf.Small J] [Nonempty J]
    {tile : J → V.Sector} (leg : Legal tile) (bt : ∀ j, v.Bound (tile j)) :
    Nonempty (v.Forest tile) := by
  obtain ⟨K,m,⟨k⟩,f,enc,br⟩ := move_codes shelf leg 5
  have := Script.fit (K := K)
  have := Scale.Small.testable shelf J
  let W := J ×ᵢ Script K iterCap
  let parent (t : ℕˢ) (w : W) := ipair (ifst w) (Script.keep k t (isnd w))
  obtain ⟨z,lz,z0,zs⟩ := idc.braid (x := fun w : W => tile (ifst w)) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (leg J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) ‹Plot x›)))
    (fun t w p => f (Script.read k t (isnd w)) (v.trim (p (parent t w))))
    (br (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) × ρ.1.1.1.2) (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2
              ⟨ρ.1.1.1.2, h⟩ else ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
       Fin ρ.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty K) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) W) J_1) ‹Plot x›))) (legal_auto iterCap J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) W) J_1) ‹Plot x›))))) (legal_auto k J_1))) (.sup (.inf (.read
      (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
      (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ =>
      ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) W) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ =>
      Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push
      ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty iterCap) K) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) W) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) W) J_1) ‹Plot x›))))) (legal_auto k J_1)))))) (.const (by exact fun I => plot_fun fun J r x a => legal_auto v.north J))) (.const
      (by exact fun I => plot_fun fun J r x a => legal_auto v.south J))))
  have small : shelf.Small (HFin (iterCap+1)) :=
    Scale.small_hFin (by push_cast; unfold iterCap; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast (ScaleSeq.SlackN 680000000) + 1
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := ScaleSeq.Cloud 685000000
                                                     let q7 := Tropic.Step.zero q5
                                                     have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@ScaleSeq.Cloud_growth _))
                                                       (Tropic.Step.of_zero q5 q6 true q3)
                                                     let q10 := Tropic.Step.one q5
                                                     have q11 := Tropic.Step.cmp_link q5 (Scale.v shelf) q6 q10 (@And.left _ _ shelf_cmp) q9
                                                     let q12 := ScaleSeq.Slack 680000000
                                                     let q13 := ScaleSeq.Q 510000000
                                                     have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v shelf) q12) q13) (ScaleSeq.Q 1000000000000))
                                                     have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                     let q16 := ScaleSeq.Slack 0
                                                     let q17 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q12))
                                                                                        (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => q16) fun h => Tropic.Step.cost q5 q13))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q13)
                                                       (Tropic.fork q5 7 (fun h => ScaleSeq.Q 1000000000000) fun h => Tropic.Step.cost q5 (ScaleSeq.Q 1000000000000))) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q6) fun h => hnatCast
                                                       (ScaleSeq.SlackN 680000000)) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (hnatCast (ScaleSeq.SlackN 680000000)) q12) fun h => Tropic.Op.sub q5 q16 q13))) }
                                                     have q18 := Tropic.spot_intro q5 q17 2 (Tropic.Step.cost q5 q12) 11 rfl rfl
                                                     have q19 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q15)
                                                     have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl))) _ q19
                                                     have q23 := fun (q21 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@ScaleSeq.Slack_growth _))
                                                       (Tropic.Step.of_zero q5 q12 true q21)
                                                     let q24 := Tropic.Step.two q5
                                                     have q25 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v shelf) q12) q13) (ScaleSeq.Q 1000000000000))
                                                     have q26 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q17 3 q12 11 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q12) q23 q25
                                                     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 10 _ 11 rfl rfl) q10 _
                                                       (@Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _
                                                       (@Tropic.spot_intro q5 q17 11 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q17 3 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 10 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                     have q35 := Tropic.spot_intro q5 q17 11 (Tropic.Op.sub q5 (hnatCast (ScaleSeq.SlackN 680000000)) q12) 11 rfl rfl
                                                     have q36 := Tropic.Op.eqSub q5 (hnatCast (ScaleSeq.SlackN 680000000)) q12
                                                     have q37 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast (ScaleSeq.SlackN 680000000)) q12)) q36 (ScaleSeq.SlackN_cast 680000000)
                                                     have q43 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                     have q45 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                     have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 509999999) q13 q10) (@Iff.refl _) (ScaleSeq.Q_gap q45)
                                                     have q47 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q17 6 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q5 q13)
                                                       (Tropic.Step.cmp_z _ _ _ _ q46) q25
                                                     have q50 := And.right (And.right (And.right (ScaleSeq.Slack_growth 0)))
                                                     have q51 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q16 q13)) (Tropic.Op.eqSub q5 q16 q13) q50
                                                     have q52 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q17 12 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ true q51)
                                                     have q56 := fun (q48 : ¬Tropic.Cmp q5 q24 q16 q13) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 6 q13 11 rfl rfl) q48 :);
                                                       have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) q52 :);
                                                       have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q16 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 12 _ 11 rfl rfl) q13 _
                                                       (Tropic.spot_intro q5 q17 6 q13 11 rfl rfl) q16 _ (Tropic.spot_intro q5 q17 4 q16 11 rfl rfl) (@Tropic.Op.subRow q5 q16 q13))) _ q53 :);
                                                       (Tropic.Lin.finish q5 q17 true q16 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q17 4 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) q54 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q7 q16) (@And.left _ _
                                                       (ScaleSeq.Slack_growth 0))) :)
                                                     have q57 := @Nat.le_of_ble_eq_true (Nat.succ 0) 680000000 rfl
                                                     have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q16 q10) (@Iff.refl _) (ScaleSeq.Slack_gap q57)
                                                     have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q13 11 rfl rfl) (Classical.byContradiction q56)
                                                       (Tropic.Step.cmp_z _ _ _ _ q58) q25
                                                     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.ofOne q5 q17 _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl))) _
                                                       (@Tropic.Mag.marked q5 q17 _ q13 _ (@Tropic.spot_intro q5 q17 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q14)))) _
                                                       (Tropic.Mag.plus _ _ _ _ q47 _ q59)
                                                     have q61 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                     have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q16 11 rfl rfl) q58 q11 _ q60 q61
                                                     have q63 := Tropic.spot_intro q5 q17 7 (ScaleSeq.Q 1000000000000) 11 rfl rfl
                                                     have q64 := Tropic.Step.cost_lb q5 (ScaleSeq.Q 1000000000000)
                                                     have q65 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 1000000000000 rfl
                                                     have q66 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (ScaleSeq.Q 1000000000000) q10) (@Iff.refl _) (ScaleSeq.Q_gap q65)
                                                     have q67 := Tropic.Mag.weak _ _ _ q24 _ _ q63 _ _ (@Tropic.spot_intro q5 q17 8 _ 11 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q66) q25
                                                     have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ _ _ (@Tropic.spot_intro q5 q17 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q67
                                                     have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.ofOne q5 q17 _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl))) _ q68
                                                     have q70 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 7))))))) 11 rfl rfl
                                                     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) _ _ q63 q66 q11 _ q69 q70
                                                     have q73 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 1000000000000) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@ScaleSeq.Cloud_growth _)))
                                                     have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q6 11 rfl rfl) q73 q11 _ (@Tropic.Mag.weak q5 q17 _ _ q6 _
                                                       (Tropic.spot_intro q5 q17 9 q6 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) (@And.left _ _ shelf_cmp) q9 (@Tropic.Mag.leftMark q5 _ _ q12 q15))
                                                       (@Tropic.checked q5 q17 _ 11 rfl rfl)
                                                     have q76 := fun (q1 : ¬Scale.Mod shelf q2) => have q31 := (fun (q29 : Tropic.Cmp q5 q24 q2 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q17 _ _ q10 _
                                                       (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q5 q17 _ q24 q2 _ (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q29 (@Tropic.Step.cmp_z q5 _ q2 q10 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q17 _ 11 rfl rfl)) :);
                                                       have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q28)
                                                       (Tropic.Pack.spot (Nat.pow 11 0)) q32 :); have q40 := (fun (q27 : ¬Tropic.Cmp q5 q24 q2 q12) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                       (Tropic.spot_intro q5 q17 3 q12 11 rfl rfl) q27 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q34 (Tropic.Pack.spot (Nat.pow 11 11))
                                                       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q35 q37) :); (Tropic.Lin.finish q5 q17 false q2 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 10)))))) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 11))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q33 _ q38) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v shelf) q2 q10 q1) :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q12 11 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z q5 (Scale.v shelf) q2 q10 q1) q25 :);
                                                       have q42 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q26 _ q41) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q10 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q17 1 q2 11 rfl rfl) q1 q11 _ q42 q43 :); have q72 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q62) q71 :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q74) :)
                                                     exact Classical.byContradiction q76))
  have := Scale.Small.testable shelf (HFin (iterCap+1))
  let time (i : HFin (iterCap+1) ×ᵢ W) := hval (ifst i)
  let y i := v.trim (z (time i) (parent (time i) (isnd i)))
  refine ⟨⟨_,time,by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (iterCap + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (iterCap + 1))) W) J) ‹Plot x›))), fun i =>
                       ?_, y,by exact fun I => plot_fun fun J_1 r x a => Plot.app (legal_trim v J_1) (Plot.app (Plot.app (lz J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (iterCap + 1)) J_1) (Transfer.Prog.plot_read
                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin
                                  (iterCap + 1))) W) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
                                  (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                                  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1)
                                  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                  (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J)
                                  (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                  (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                  (GermKit.U.standard Type) Transfer.Prog.empty (HFin (iterCap + 1))) W) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2)
                                  (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
                                  ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty iterCap) K) J_1) (Transfer.Prog.plot_read
                                  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                  (fixed ℕ) Transfer.Prog.empty (iterCap + 1)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                  (GermKit.U.standard Type) Transfer.Prog.empty (HFin (iterCap + 1))) W) J_1) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Script K iterCap)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                                  (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (iterCap + 1))) W) J_1) ‹Plot x›))))) (legal_auto k J_1)))))),fun _ =>
                                  v.bound_trim _, ?_, ?_⟩⟩
  · unfold time
    suffices ∀ n (j : HFin (n+1)), hval j ≤ n from this _ _
    (suffices q0 : ∀ (n : ℕ), ∀ (j : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ n (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), j.val ≤ n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q26 : (∀ (q1 : NSA.Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ), Rep q2.stage q1 q3 → Transfer.Tr q2.stage (∀ (x : NSA.Obj.El (HFin (q1 + 1))), hval x ≤ q1) fun i => ∀ (y : Fin
          (q3 i + 1)), y.val ≤ q3 i) := fun (q1 : NSA.Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q1 _ q3
          (@Transfer.Prog.models_empty q2.stage) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q2.stage ℕ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat q1 1) _ q6 :); let q8 := (q1 + 1 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q3 i + 1) (@Transfer.Prog.models_empty q2.stage) q7 :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q24 := (fun (q11 : NSA.Obj.El (HFin q8)) (q12 : Reidx q2.stage) (q13 : (i : ShelfModel.Sample) → Fin (q3 (q12.run i) + 1))
          (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q1 _ (fun i => q3 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q4 q12) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q12.stage ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q1 1) _ q16 :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q3 (q12.run i) + 1) (@Transfer.Prog.models_empty q12.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
          (HFin q8) _ q11 _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q8 q11) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q11) _ (fun i => (q13 i).val)
          (@Transfer.Prog.models_empty q12.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q1 _ (fun i => q3 (q12.run i)) q21 (Rep.reidx q4 q12) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q22 :) :); (@Transfer.tr_all q2.stage (HFin q8) (fun i => Fin (q3 i + 1)) (fun j => hval j ≤ q1) (fun i j => j.val ≤ q3 i) q10 q24 :)
        have q27 := Transfer.tr_all _ _ (fun n => ∀ (j : NSA.Obj.El (HFin (n + 1))), hval j ≤ n) (fun i n => ∀ (j : Fin (n + 1)), j.val ≤ n) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q26
        exact Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0))); omega
  · intro j
    obtain ⟨t,ht⟩ : ∃ t : HFin (iterCap+1), hval t = 0 := by
      generalize iterCap = n; (suffices q0 : ∀ (x38 : ℕ), @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun (t : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) => @Eq ℕ t.val
                                 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q7 := n + 1
                                  have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                                    have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q21 := (fun (q10 : NSA.Obj.El (HFin q7)) (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i) + 1))
                                    (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q11.stage ℕ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q11.run i) + 1) (@Transfer.Prog.models_empty q11.stage) q16 :);
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ q10 _ q12 q17 q13 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 q10) _ q18 :); (Transfer.tr_eq _ _
                                    (hval q10) _ _ _ q19 (@Transfer.tr_std q11.stage ℕ 0) :) :); have q22 := (Transfer.tr_ex (HFin q7) _ (fun t => hval t = 0) (fun i t => t.val = 0) q9 q21 :); have q24 := (Transfer.finish _ _ q22 (fun
                                    (q23 : ShelfModel.Sample) => q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
                                  exact Transfer.doneClose _ _ q27); clear n; intro n); exact ⟨0,rfl⟩
    refine ⟨ipair t (ipair j (Script.constant k)), ?_⟩
    simp [y,parent,time,ht,z0,v.trim_of (bt j)]
  · intro i h a mv
    obtain ⟨c,hc⟩ := enc _ _ mv
    obtain ⟨u,u₁,u₂⟩ := Script.extend k (isnd (isnd i)) h c
    obtain ⟨t,ht⟩ : ∃ t : HFin (iterCap+1), hval t = time i + 1 := by
      revert h; generalize time i = b; generalize iterCap = n
      (suffices q0 : ∀ (x47 : ℕ), ∀ (x48 : ℕ), (x47 < x48) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x48 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun (t : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x48 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) => @Eq ℕ t.val
         (@HAdd.hAdd ℕ ℕ ℕ _ x47 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q12 := n + 1
          have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q33 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q1 ℕ 1) :);
            have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q11 :);
            have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q28 := (fun (q15 : NSA.Obj.El (HFin q12)) (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (q4 (q16.run i) + 1)) (q18 : Rep q16.stage q15 q17) =>
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
            (fun i => 1) q19 (@Transfer.tr_std q16.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _
            (fun i => q4 (q16.run i) + 1) (@Transfer.Prog.models_empty q16.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q12) _ q15 _ q17 q22 q18 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hval._proof_1 q12 q15) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q16.stage ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat b 1) _ q26 :);
            (Transfer.tr_eq _ _ (hval q15) _ _ _ q24 q27 :) :); have q29 := (@Transfer.tr_ex q1 (HFin q12) (fun i => Fin (q4 i + 1)) (fun t => hval t = b + 1) (fun i t => t.val = q2 i + 1) q14 q28 :); have q31 := (fun
            (q30 : ShelfModel.Sample) => q0 (q2 q30) (q4 q30) :); have q32 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q8 q29) q31 :); (Transfer.doneBase q1 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
          exact Transfer.doneClose _ _ q37); clear b n; intro b n); intro g; exact ⟨⟨_,by omega⟩,rfl⟩
    refine ⟨ipair t (ipair (ifst (isnd i)) u), ?_⟩
    simp [y,parent,time,ht,zs _ h,u₁,u₂,← hc]
    have ba := mv.bound (v.bound_trim _) (by rintro _ ⟨j,rfl⟩; exact bt j)
    rw [← hc] at ba
    exact v.trim_of ba

end OAI.NumberTheory.RankCircuits.XTR.Vertical
