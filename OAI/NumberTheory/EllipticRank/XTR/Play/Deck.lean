-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Atom
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Fold

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
/-- List of tokens (both signs), waves in one bay. Base indexed by reads;
paths intended prefix sums. -/
structure Deck (E : Lab C) [Deep G] where
  bay : Bay E (peak G)
  tok : Tok → E.Ray
  legal : Legal tok
  wave (t s) : bay.Wave (tok (ipair t s)) (tok (ipair t (rev s)))


namespace Deck
variable (d : Deck E)

def base (r : Reads) (s : Bit) := d.tok (ipair (readName r) s)
def path (b : Bit) (q : Page) (s : Bit) (j : ℕˢ) := d.tok (ipair (pathName b q j) s)
def x (u : Pairing) := d.base {u}
def a (u : Pairing) (c : Cell) (s : Bit) :=
  (d.x u (side c s)).bend (dial G c s)
/-- Instruction applied to singleton wave of base. -/
def atom (b : Bit) (q : Page) (s : Bit) (i : Bank) :=
  d.a (ipair b i) (q i) s

theorem legal_base : Legal d.base := by unfold base; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (d.legal J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
  (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
  (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J_1) (Plot.app (legal_read J_1)
  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›))
theorem legal_path : Legal d.path := by unfold path; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (d.legal J_3) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J_3) (Plot.app (Plot.app (Plot.app (Player.legal_path J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
theorem legal_x : Legal d.x := by unfold x; exact fun I => plot_fun fun J r x a => Plot.app (legal_base d J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) J) ‹Plot x›))
theorem legal_a : Legal d.a := by unfold a; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Ray.legal_bend J_2) (Plot.app (Plot.app (legal_x d J_2) (Plot.app
                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_side J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (Plot.app (Plot.app (legal_dial J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2)))) ‹Plot x_2›)
theorem legal_atom : Legal d.atom := by unfold atom; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_a d J_3)
                                          (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
                                          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) J_3) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›))) (Plot.app (Plot.app
                                          (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Bank J_3)) (legal_auto Cell J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))

theorem base_wave (r s) : d.bay.Wave (d.base r s) (d.base r (rev s)) := d.wave _ _
theorem path_wave (b q s j) :
    d.bay.Wave (d.path b q s j) (d.path b q (rev s) j) := d.wave _ _
theorem x_wave (u s) : d.bay.Wave (d.x u s) (d.x u (rev s)) := d.base_wave _ _
theorem a_wave (u c s) : d.bay.Wave (d.a u c s) (d.a u c (rev s)) := by
  unfold a
  rw [side_rev,dial_rev]
  exact (d.x_wave ..).bend (dial_tame ..) (dial_whole _ _)
theorem atom_wave (b q s i) :
    d.bay.Wave (d.atom b q s i) (d.atom b q (rev s) i) := d.a_wave ..

def Box (r : ℤˢ) := ∀ t, (d.tok t).ZBox r

/-- Paths implement running programs through peak. -/
structure Plays : Prop where
  zero (b q s) : d.path b q s 0 ≈ᵣ[peak G] 0
  step (b q s i) :
    d.path b q s (hval i + 1) ≈ᵣ[peak G] d.path b q s (hval i) + d.atom b q s i

theorem smallCard : G.res (hcard Bank) ≼ₐ[peak G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           let q2 : (Hy ℝ) := hnatCast (hcard Bank)
                                                           let q3 := Scale.v polish
                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                           let q7 := Tropic.Step.one q6
                                                           have q8 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                                                           let q9 := Q 506000000
                                                           have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
                                                           have q11 := Tropic.Step.cmp_link q6 q3 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                           have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                           have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                                                           let q14 := Scale.R.val (Scale.res G q3)
                                                           let q15 := q3 - q14
                                                           let q16 := Tropic.Step.cost q6 q3
                                                           have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q18 := Tropic.Op.sub q6 2 q3
                                                           let q19 := Scale.R.val (Scale.res G q2)
                                                           let q20 := q2 - q19
                                                           let q21 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h =>
                                                                                              q16) fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q18) fun h => Q 510000000) (Tropic.fork q6 6 (fun h => Q 509000000)
                                                                                              (Tropic.fork q6 7 (fun h => q14) fun h => 2)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q14)
                                                             fun h => q19) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q9) (Tropic.fork q6 12 (fun h => q9) fun h => q20))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => q2) fun h =>
                                                             Tropic.Op.sub q6 q2 (hnatCast N)) (Tropic.fork q6 16 (fun h => hnatCast N) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (hnatCast N) q9) fun h => Tropic.Step.cost q6
                                                             (Q 509000000))))) }
                                                           have q22 := Tropic.spot_intro q6 q21 5 (Q 510000000) 15 rfl rfl
                                                           have q23 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
                                                           have q24 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q23)
                                                           have q25 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                                                           have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q22 q13 q11 _ q24 q25
                                                           let q28 := Tropic.Step.two q6
                                                           have q29 := Tropic.spot_intro q6 q21 6 (Q 509000000) 15 rfl rfl
                                                           have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl)
                                                           have q31 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q30)
                                                           have q34 := fun (q32 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                                                           have q39 := fun (q27 : Tropic.Cmp q6 q28 q16 q7) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q27 q34 (Tropic.Mag.twoMark q6 q9) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _
                                                             (Tropic.Mag.plus _ _ _ _ q31 _ q35) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl)
                                                             (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q36 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q37
                                                             (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
                                                           have q40 := Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.cost_ub _ _ q39) q34
                                                           have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q40
                                                             (@Tropic.Mag.leftMark q6 _ _ _ q23)
                                                           have q44 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q4 q11 _ q41 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q42) :)
                                                           have q45 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q44)
                                                           have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q45
                                                           have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                             (Tropic.Op.subRow q6 q3 q14)
                                                           have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) q7 _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q21 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q3 _
                                                             (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                           have q52 := fun (q50 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q50)
                                                           have q53 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (Classical.byContradiction q52)
                                                           have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q53 2
                                                           have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q49) _ q54
                                                           have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) q7 _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q18 _
                                                             (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                           have q63 := fun (q59 : Tropic.Cmp q6 q28 q3 q7) => have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ (@Tropic.Mag.plus q6 q21 q9 _ q31 _
                                                             (@Tropic.Mag.plus q6 q21 q9 _ (@Tropic.Mag.weak q6 q21 q9 q28 q16 _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                             (Tropic.Step.cost_ub _ _ q39) q34 (Tropic.Mag.twoMark q6 q9)) _ (@Tropic.Mag.weak q6 q21 q9 q28 q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q7 _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q59 q40 (Tropic.Mag.twoMark q6 q9)))) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q61 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                           have q64 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q63
                                                           have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q64 2
                                                           have q70 := fun (q57 : ¬Tropic.Cmp q6 q28 q3 q18) => have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q57 :);
                                                             have q67 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.spot (Nat.pow 15 4)) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q58) _ q67 :);
                                                             (Tropic.Lin.finish q6 q21 false q3 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))
                                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 4)))) q68 0
                                                                (@Tropic.checked q6 q21 _ 15 rfl rfl) q40 :)
                                                           have q71 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q40
                                                           have q73 := Tropic.spot_intro q6 q21 9 (Tropic.Step.cost q6 q14) 15 rfl rfl
                                                           have q74 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 q14)
                                                           have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (@Tropic.Mag.marked q6 q21 _ q9 _ (@Tropic.spot_intro q6 q21 11 _ 15 rfl rfl)
                                                             (@Tropic.Mag.leftMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _)))
                                                           have q86 := fun (q84 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q6 q9 true q84)
                                                           have q87 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q9) q86 q74
                                                           have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q20 _ (@Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q19 _
                                                             (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q19))) _ (@Tropic.Lin.rzPlus q6 q21 _
                                                             (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 15 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 q21 14 q2 15 rfl rfl)
                                                             (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _
                                                             (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                           have q92 := Tropic.spot_intro q6 q21 11 (Tropic.Step.cost q6 q9) 15 rfl rfl
                                                           have q93 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q9) (Q 509000000))
                                                           have q94 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
                                                           have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (Tropic.Mag.marked _ _ _ _ _ q92 q94)
                                                           have q97 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 15 _ 15 rfl rfl) _ _
                                                             (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q21 _ _
                                                             (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                           have q98 := Tropic.spot_intro q6 q21 15 (Tropic.Op.sub q6 q2 (hnatCast N)) 15 rfl rfl
                                                           have q99 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                           have q100 := Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q98 q99)
                                                           have q102 := Tropic.spot_intro q6 q21 17 (Tropic.Op.sub q6 (hnatCast N) q9) 15 rfl rfl
                                                           have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                           have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ q98 _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _
                                                             (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ q102 q9 _
                                                             (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                           have q110 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                           have q111 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                           have q112 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q98 q110) (Tropic.Pack.spot (Nat.pow 15 17))
                                                             (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q102 q111)
                                                           have q114 := fun (q106 : ¬Tropic.Cmp q6 q28 q9 q2) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) q106 :);
                                                             have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q108 :);
                                                             (Tropic.Lin.finish q6 q21 true q9 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 15 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
                                                                (Nat.pow 15 17)))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q112) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _
                                                             (@Q_large _))) :)
                                                           have q117 := fun (q105 : Tropic.Good q6 true true q2) => have q115 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (hcard (HFin N))) q105 :);
                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q114) q86 q115 :)
                                                           have q119 := fun (q96 : ¬Tropic.Cmp q6 q28 q2 q9) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) q96 :);
                                                             have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
                                                             (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :); (Tropic.Lin.finish q6 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q104) 0
                                                                                                                 (@Tropic.checked q6 q21 _ 15 rfl rfl) q117 :)
                                                           have q120 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q114) q86
                                                           have q121 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q9) (Q 509000000))
                                                           have q122 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Classical.byContradiction q119) q120 q121
                                                           have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q21 _ q28 q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ q92 (Tropic.Step.cost_lb q6 q9) q86
                                                             (@Tropic.Mag.twoMark q6 _)) _ q122
                                                           have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.marked q6 q21 _ _ _ (@Tropic.spot_intro q6 q21 18 _ 15 rfl rfl)
                                                             (@Tropic.Mag.rightMark q6 _ _ _ q93)) _ (@Tropic.Mag.weak q6 q21 _ q28 _ _ q29 _ _ (@Tropic.spot_intro q6 q21 18 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                             (Tropic.Step.cmp_z _ _ _ _ q10) q121))
                                                           have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q125 (@Tropic.checked q6 q21 _ 15 rfl rfl)
                                                           have q128 := fun (q91 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) q91 q11 _ (Tropic.Mag.plus _ _ _ _ q95 _ q123) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q127 := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q124 q126) (@Tropic.Mag.forceOut q6 q21 _ _ q7 _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q22 q13 q11 _ (@Tropic.Mag.weak q6 q21 _ _ _ _ q22 q7 _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q6 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q93))) q25) :);
                                                             (Tropic.Mag.finish _ _ q127 :)
                                                           have q129 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q128)
                                                           have q130 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q20) (@Iff.refl _) q129
                                                           have q134 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 15 10)))))) 15 rfl rfl
                                                           have q140 := Tropic.Lin.ofGood _ _ false q19 true _ _ q102 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                           have q142 := Tropic.Lin.ofGood _ _ false q19 true _ _ q98 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                           have q157 := fun (q154 : Tropic.Good q6 true false q18) => have q155 := (Tropic.Step.sign_zero _ _ q154 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q40 q155 :)
                                                           have q161 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q30)
                                                           have q162 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl)
                                                           have q164 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                                                           have q166 := fun (q1 : ¬Grow (peak G) (Scale.res G q2) 1) => have q82 := (fun (q81 : Tropic.Cmp q6 q14 q19 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q81) :);
                                                             have q132 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q82 q11 :); have q136 := (fun
                                                             (q90 : Tropic.Cmp q6 q28 q19 q20) => have q131 := (Tropic.Step.cmp_link _ _ _ _ q90 (Tropic.Step.cmp_z _ _ _ _ q82) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                             have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q130 q131 _
                                                             (Tropic.Mag.plus _ _ _ _ q132 _ q133) q134 :); (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                             (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q89) (Tropic.Pack.spot (Nat.pow 15 13)) q137 :);
                                                             have q145 := (fun (q88 : ¬Tropic.Cmp q6 q28 q19 q9) => have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) q88 :);
                                                             have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) q140 :);
                                                             have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q142 _ q141 :); (Tropic.Lin.finish q6 q21 false q19 true (Tropic.Pack.spot
                                                             (Nat.pow 15 10)) (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.spot (Nat.pow 15 13)))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 15 17)))))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q143) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q82) :) :);
                                                             have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Classical.byContradiction q145)
                                                             (Tropic.Step.cmp_z _ _ _ _ q82) q74 :); have q147 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q87 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q82 q11 _ q147 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q150 := (fun
                                                             (q56 : Tropic.Promo q6 true q18 q14) => have q72 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q71 :); have q75 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                             (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) _ _ q73 (Tropic.Step.cost_lb q6 q14) q72 q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q21 _ q14 _
                                                             (@Tropic.spot_intro q6 q21 9 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _))) _ q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _
                                                             (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q16 _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                             (Tropic.Step.cost_ub _ _ q39) q34 q74) _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q18 _
                                                             (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Classical.byContradiction q70) q40 q74) _ (@Tropic.Mag.weak q6 q21 _ q28 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q14 _
                                                             (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q71 q74))) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _
                                                             (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ q77 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q79 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q148) :) :);
                                                             have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) q150 :); have q159 := (fun (q47 : ¬Tropic.Promo q6 true q18 q15) =>
                                                             have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) q47 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 15 7))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q152 :); (Tropic.Lin.finish q6 q21 true q18 false (Tropic.Pack.spot (Nat.pow 15 4))
                                                             (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                             (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                             (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q153) 0
                                                             (@Tropic.checked q6 q21 _ 15 rfl rfl) q157 :) :); have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :); have q163 := (Tropic.Mag.plus _ _ _ _
                                                             (Tropic.Mag.plus _ _ _ _ q161 _ q162) _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q16 _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _
                                                             (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) (Tropic.Step.cost_ub _ _ q39) q34 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.plus q6 q21 _ _
                                                             (@Tropic.Mag.weak q6 q21 _ q28 q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Classical.byContradiction q70) q40
                                                             (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q21 _ q28 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) q160 q71
                                                             (Tropic.Mag.twoMark q6 (Scale.v G))))) :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q46 (Tropic.Step.cmp_link _ q28 _ _ q160 q71) _ q163 q164 :); (Tropic.Mag.finish _ _ q165 :)
                                                           exact Classical.byContradiction q166)

variable {d}

theorem Plays.fold (p : d.Plays) (b q s) : Fold (peak G) (d.atom b q s) (d.path b q s) :=
  ⟨by exact fun I => Plot.app (Plot.app (Plot.app (legal_atom d I) (legal_auto b I)) (legal_auto q I))
        (legal_auto s I), by exact fun I => Plot.app (Plot.app (Plot.app (legal_path d I) (legal_auto b I)) (legal_auto q I)) (legal_auto s I),p.zero b q s,fun _ _ => (d.path_wave ..).fst.mild,p.step b q s⟩

theorem Plays.score (p : d.Plays) (b q s) :
    d.bay.Score (d.atom b q s) (d.path b q s N) :=
  (p.fold b q s).score smallCard (fun _ => (d.atom_wave ..).beam.span)

/-- Can expand pairing against calibrated testers (also superadditive
inequality against mild testers) for the prefix. -/
theorem Plays.score_at (p : d.Plays) (b q s) {j} (h : j ≤ N) :
    d.bay.Score (Fold.mask (d.atom b q s) j) (d.path b q s j) :=
  (p.fold b q s).score_at smallCard (fun _ => (d.atom_wave ..).beam.span) _ h

def twin (t : Tok) : Tok := @Transfer.Prog.read (@Sigma ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Prod (@Prod Bool (@Prod (Finset (Bool × Fin (delta% (delta% ρ.1).2))) (@Prod Bool (@Prod ((Fin
  (delta% (delta% ρ.1).2)) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% ρ.1).2)
  (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) Bool)) (fun (ρ : @Sigma ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Prod (@Prod Bool (@Prod (Finset (Bool × Fin (delta% (delta% ρ.1).2))) (@Prod Bool (@Prod
  ((Fin (delta% (delta% ρ.1).2)) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
  (delta% (delta% ρ.1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) Bool)) => @Prod (@Prod Bool (@Prod (Finset (Bool × Fin (delta% (delta% (delta% ρ.1).1).2))) (@Prod Bool (@Prod ((Fin (delta% (delta% (delta% ρ.1).1).2)) → @Fin
  (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
  (delta% (delta% (delta% ρ.1).1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) Bool) (fun ρ => ((delta% (delta% ρ.2).1), !(delta% (delta% ρ.2).2))) (@Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun
  (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Prod (@Prod Bool (@Prod (Finset (Bool × Fin (delta% (delta% ρ.1).2))) (@Prod Bool (@Prod ((Fin (delta% (delta% ρ.1).2)) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2))
  (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% ρ.1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))) Bool) Tok (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) t) Tok (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 let q6 := GermKit.U.standard Type
                                 let q16 := cap + cap
                                 let q17 := q16 + 1
                                 let q25 := q17 + 1
                                 have q88 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
                                   have q86 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                   have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) q7 q9 :);
                                   have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 i))
                                   (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset
                                   (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :);
                                   have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℕ 1)) :);
                                   have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   Fin ρ.2) _ _ q32 :); have q84 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                   (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) q5) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ q16 _ (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q1 ℕ 1) :);
                                   have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 i + q4 i + 1)
                                   (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q1 ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 i + q4 i + 1 + 1) (@Transfer.Prog.models_empty q1) q24 :);
                                   have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4 i + q4 i + 1 + 1)) q15 q27 :);
                                   have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1))
                                   (@Transfer.Prog.models_empty q1) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 i + 1)) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Page EndPos) _ (fun i => (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q35 :);
                                   have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 i) → Fin
                                   (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q14 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                   (ProdObj Reads Row) _ (fun i => Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 × ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1))
                                   (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q42 (@Transfer.tr_std q1 Type Bool) :);
                                   have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q83 := (fun (q45 : Reidx q1) (q46 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin
                                   (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) × Bool) (q47 : Rep q45.stage t q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                   (QN 506000000) _ (fun i => q2 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q3 q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q4
                                   (q45.run i)) q48 (Rep.reidx q5 q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin
                                   (ρ.1.2 + 1)) × Bool) Tok _ t _ q46 q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q45.stage)
                                   (@Transfer.tr_std q45.stage Type Bool) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q45.run i))) q51 (@Transfer.Prog.rep_readType _ _ _ _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q3 q45))) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :);
                                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 (q45.run i))) (@Transfer.Prog.models_empty q45.stage) q53 :); have q55 := (Transfer.Prog.rep_readType _
                                   (fun ρ => Finset ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2 (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q55 :);
                                   have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q3 q45))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4
                                   (q45.run i) + q4 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q5 q45)) (Rep.reidx q5 q45))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ 1 _ (fun i => 1) q58 (@Transfer.tr_std q45.stage ℕ 1) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q59 :);
                                   have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 (q45.run i) + q4 (q45.run i) + 1) (@Transfer.Prog.models_empty q45.stage) q60 :);
                                   have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q61 (@Transfer.tr_std q45.stage ℕ 1) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 (q45.run i) + q4 (q45.run i) + 1 + 1)
                                   (@Transfer.Prog.models_empty q45.stage) q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin
                                   (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) q57 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _
                                   (fun i => Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) (@Transfer.Prog.models_empty q45.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _
                                   (fun i => q2 (q45.run i) + 1) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q3 q45)) (@Transfer.tr_std q45.stage ℕ 1))) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 (q45.run i) + 1)) q68 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Page EndPos) _ (fun i => (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2
                                   (q45.run i) + 1)) q51 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2
                                   (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q56 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
                                   have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Reads Row) _ (fun i => Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4
                                   (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q51 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1))
                                   (@Transfer.Prog.models_empty q45.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q79 (@Transfer.tr_std q45.stage Type Bool) :);
                                   have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :); have q82 := (@Transfer.Prog.fits q45.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Bool × Finset
                                   (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.1.2) × Bool × (Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) × Fin
                                   (ρ.1.1.2 + 1)) × Bool) (fun ρ => (ρ.2.1, !ρ.2.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin
                                   (ρ.1.2 + 1)) × Bool) Tok (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) t) Tok
                                   (fun i => ⟨⟨⟨PUnit.unit, q2 (q45.run i)⟩, q4 (q45.run i)⟩, q46 i⟩) q50 q81 :); (Transfer.doneBase q45.stage _ q82 :) :); (Transfer.discharge _ _ Tok _ _ q44 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :)
                                 exact Transfer.doneClose _ _ q88))

@[simp] theorem twin_pair (n s) : twin (ipair n s) = ipair n (rev s) := by (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : @Prod Bool (@Prod (Finset (Bool × Fin capture)) (@Prod Bool (@Prod ((Fin capture) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _
                                                                              (@HAdd.hAdd ℕ ℕ ℕ _ (x4 + x4) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture
                                                                              (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))))), ∀ (s : Bool), ((x5, s).1, !(x5, s).2) = (x5, !s) from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               let q6 := GermKit.U.standard Type
                                                                               let q16 := cap + cap
                                                                               let q17 := q16 + 1
                                                                               let q25 := q17 + 1
                                                                               let q32 := N + 1
                                                                               let q37 := ProdObj Page EndPos
                                                                               let q42 := ProdObj Reads Row
                                                                               have q131 := fun (q50 : ShelfModel.Stage) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
                                                                                 (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 Type Bool) :); have q129 := (fun (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q50 (QN 506000000) q51) =>
                                                                                 have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q51 (@Transfer.Prog.models_empty q50) q52 :); have q57 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q51 i)) q55 q57 :);
                                                                                 have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i =>
                                                                                 Bool × Fin (q51 i)) (@Transfer.Prog.models_empty q50) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q60 :);
                                                                                 have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q51 i))) (@Transfer.Prog.models_empty q50) q61 :);
                                                                                 have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q51 i)) (@Transfer.Prog.models_empty q50) q57 :);
                                                                                 have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q51 i + 1) (@Transfer.Prog.models_empty q50)
                                                                                 (@Transfer.Prog.rep_read q50 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q50 _ _ _ _ _ _ _ q56
                                                                                 (@Transfer.tr_std q50 ℕ 1))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q127 := (fun (q53 : ShelfModel.Sample → ℕ)
                                                                                 (q54 : Rep q50 (QN 503600000) q53) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q53 i + q53 i)
                                                                                 (@Transfer.Prog.models_empty q50) (@Transfer.Prog.rep_read q50 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                                                                 (@Transfer.Prog.models_push q50 _ _ _ _ _ _ q53 (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ _ _ q53 (@Transfer.Prog.models_empty q50) q54) q54)) :);
                                                                                 have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q64 (@Transfer.tr_std q50 ℕ 1) :);
                                                                                 have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ q17 _ (fun i => q53 i + q53 i + 1) (@Transfer.Prog.models_empty q50) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
                                                                                 (fun i => 1) q67 (@Transfer.tr_std q50 ℕ 1) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q68 :);
                                                                                 have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q53 i + q53 i + 1 + 1) (@Transfer.Prog.models_empty q50) q69 :);
                                                                                 have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin
                                                                                 (q53 i + q53 i + 1 + 1)) q63 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type) q6 _ Page _ (fun i => Fin (q51 i) → Fin (q53 i + q53 i + 1 + 1)) (@Transfer.Prog.models_empty q50) q73 :);
                                                                                 have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q51 i + 1)) q74 q76 :); have q78 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q51 i) → Fin
                                                                                 (q53 i + q53 i + 1 + 1)) × Fin (q51 i + 1)) q55 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :);
                                                                                 have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q51 i) → Fin (q53 i + q53 i + 1 + 1)) × Fin (q51 i + 1)) q62 q80 :);
                                                                                 have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i =>
                                                                                 Finset (Bool × Fin (q51 i)) × Bool × (Fin (q51 i) → Fin (q53 i + q53 i + 1 + 1)) × Fin (q51 i + 1)) q55 q82 :); have q84 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin
                                                                                 (q51 i)) × Bool × (Fin (q51 i) → Fin (q53 i + q53 i + 1 + 1)) × Fin (q51 i + 1)) (@Transfer.Prog.models_empty q50) q84 :);
                                                                                 have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q85 (@Transfer.tr_std q50 Type Bool) :);
                                                                                 have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q126 := (fun (q88 : Reidx q50)
                                                                                 (q89 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q51 (q88.run i))) × Bool × (Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53
                                                                                 (q88.run i) + 1 + 1)) × Fin (q51 (q88.run i) + 1)) × Bool) (q90 : Rep q88.stage (ipair n s) q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ (QN 506000000) _ (fun i => q51 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q52 q88) :);
                                                                                 have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q53 (q88.run i)) q91 (Rep.reidx q54 q88) :);
                                                                                 have q93 := (Transfer.Prog.models_push _ (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin
                                                                                 (ρ.1.2 + 1)) × Bool) Tok _ (ipair n s) _ q89 q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
                                                                                 (@Transfer.Prog.models_empty q88.stage) (@Transfer.tr_std q88.stage Type Bool) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _
                                                                                 (fun i => Fin (q51 (q88.run i))) q94 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                 (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q52 q88))) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :);
                                                                                 have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q51 (q88.run i))) (@Transfer.Prog.models_empty q88.stage) q96 :);
                                                                                 have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i =>
                                                                                 Finset (Bool × Fin (q51 (q88.run i)))) (@Transfer.Prog.models_empty q88.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _
                                                                                 (fun i => Fin (q51 (q88.run i))) (@Transfer.Prog.models_empty q88.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q52 q88))) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ q16 _ (fun i => q53 (q88.run i) + q53 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                                 (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                 (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q54 q88)) (Rep.reidx q54 q88))) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
                                                                                 (fun i => 1) q101 (@Transfer.tr_std q88.stage ℕ 1) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q102 :);
                                                                                 have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q53 (q88.run i) + q53 (q88.run i) + 1)
                                                                                 (@Transfer.Prog.models_empty q88.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q104
                                                                                 (@Transfer.tr_std q88.stage ℕ 1) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q105 :);
                                                                                 have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q53 (q88.run i) + q53 (q88.run i) + 1 + 1)
                                                                                 (@Transfer.Prog.models_empty q88.stage) q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q107 :);
                                                                                 have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q53 (q88.run i) + q53 (q88.run i) + 1 + 1)) q100 q108 :);
                                                                                 have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i =>
                                                                                 Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53 (q88.run i) + 1 + 1)) (@Transfer.Prog.models_empty q88.stage) q110 :);
                                                                                 have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q51 (q88.run i) + 1) (@Transfer.Prog.models_empty q88.stage)
                                                                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q52 q88)) (@Transfer.tr_std q88.stage ℕ 1))) :);
                                                                                 have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i =>
                                                                                 Fin (q51 (q88.run i) + 1)) q111 q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :);
                                                                                 have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53 (q88.run i) + 1 + 1)) × Fin
                                                                                 (q51 (q88.run i) + 1)) q94 q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53 (q88.run i) + 1 + 1)) × Fin (q51 (q88.run i) + 1)) q99 q117 :);
                                                                                 have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i =>
                                                                                 Finset (Bool × Fin (q51 (q88.run i))) × Bool × (Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53 (q88.run i) + 1 + 1)) × Fin (q51
                                                                                 (q88.run i) + 1)) q94 q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q51 (q88.run i))) × Bool × (Fin (q51 (q88.run i)) → Fin (q53 (q88.run i) + q53
                                                                                 (q88.run i) + 1 + 1)) × Fin (q51 (q88.run i) + 1)) (@Transfer.Prog.models_empty q88.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Type) q6 _ Bit _ (fun i => Bool) q122 (@Transfer.tr_std q88.stage Type Bool) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q123 :);
                                                                                 have q125 := (@Transfer.Prog.fits q88.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin
                                                                                 (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.1.2) × Bool × (Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) × Fin
                                                                                 (ρ.1.1.2 + 1)) × Bool) (fun ρ => (ρ.2.1, !ρ.2.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset
                                                                                 (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                                                                 (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) (ipair n s)) Tok (fun i =>
                                                                                 ⟨⟨⟨PUnit.unit, q51 (q88.run i)⟩, q53 (q88.run i)⟩, q89 i⟩) q93 q124 :); (Transfer.doneBase q88.stage _ q125 :) :);
                                                                                 (Transfer.discharge _ _ Tok _ _ q87 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q127 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q129 :)
                                                                               have q187 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                                                 (@Transfer.tr_std q1 Type Bool) :); have q185 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q8 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                                                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 i))
                                                                                 (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Type) q6 _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℕ 1)) :);
                                                                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q31 :);
                                                                                 have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q183 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) =>
                                                                                 have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4
                                                                                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) q5) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ q16 _ (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
                                                                                 (fun i => 1) q19 (@Transfer.tr_std q1 ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q20 :);
                                                                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 i + q4 i + 1) (@Transfer.Prog.models_empty q1) q21 :);
                                                                                 have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q1 ℕ 1) :);
                                                                                 have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ q25 _ (fun i => q4 i + q4 i + 1 + 1) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4 i + q4 i + 1 + 1)) q15 q27 :);
                                                                                 have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin
                                                                                 (q2 i) → Fin (q4 i + q4 i + 1 + 1)) (@Transfer.Prog.models_empty q1) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i =>
                                                                                 Fin (q2 i + 1)) q30 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Type) q6 _ q37 _ (fun i => (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin
                                                                                 (q2 i + 1)) q14 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Type) q6 _ q42 _ (fun i => Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q41 :);
                                                                                 have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q182 := (fun (q45 : Reidx q1) (q46 : (i : ShelfModel.Sample) → Bool × Finset
                                                                                 (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1))
                                                                                 (q47 : Rep q45.stage n q46) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q45.stage)
                                                                                 (@Transfer.tr_std q45.stage Type Bool) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q45.run i))) q132
                                                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage)
                                                                                 (@Rep.reidx q1 _ _ _ q2 q3 q45))) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 (q45.run i))) (@Transfer.Prog.models_empty q45.stage) q134 :);
                                                                                 have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i =>
                                                                                 Finset (Bool × Fin (q2 (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _
                                                                                 (fun i => Fin (q2 (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q2 q3 q45))) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                 (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q4 q5 q45)) (@Rep.reidx q1 _ _ _ q4 q5 q45)) :); have q140 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4 (q45.run i) + q4 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) q139 :);
                                                                                 have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q140 (@Transfer.tr_std q45.stage ℕ 1) :);
                                                                                 have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ q17 _ (fun i => q4 (q45.run i) + q4 (q45.run i) + 1) (@Transfer.Prog.models_empty q45.stage) q142 :); have q144 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q143 (@Transfer.tr_std q45.stage ℕ 1) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 (q45.run i) + q4
                                                                                 (q45.run i) + 1 + 1) (@Transfer.Prog.models_empty q45.stage) q145 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q146 :);
                                                                                 have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) q138 q147 :);
                                                                                 have q149 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i =>
                                                                                 Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) (@Transfer.Prog.models_empty q45.stage) q149 :);
                                                                                 have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q2 q3 q45))
                                                                                 (@Transfer.tr_std q45.stage ℕ 1)) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q2 (q45.run i) + 1)
                                                                                 (@Transfer.Prog.models_empty q45.stage) q151 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q152 :);
                                                                                 have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 (q45.run i) + 1)) q150 q153 :);
                                                                                 have q155 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i =>
                                                                                 (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q132 q155 :); have q157 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => ρ.1.2 × ρ.2) _ _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 (q45.run i)) → Fin (q4
                                                                                 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q137 q157 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q158 :);
                                                                                 have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4
                                                                                 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q132 q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q160 :);
                                                                                 have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2
                                                                                 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) (@Transfer.Prog.models_empty q45.stage) q161 :);
                                                                                 have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q162 (@Transfer.tr_std q45.stage Type Bool) :);
                                                                                 have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Name _ n _ q46 q163 q47 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                                 (QN 506000000) _ (fun i => q2 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q3 q45) :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q4 (q45.run i)) q167 (Rep.reidx q5 q45) :); have q180 := (fun (q48 : ShelfModel.Sample → Bool)
                                                                                 (q49 : Rep q45.stage s q48) => have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ s _ q48 q164 q49 :);
                                                                                 have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Name Bit n s) _ q165 :); have q169 := (@Transfer.Prog.models_push q45.stage
                                                                                 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok
                                                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000))
                                                                                 (QN 503600000)) (ipair n s) (fun i => ⟨⟨PUnit.unit, q2 (q45.run i)⟩, q4 (q45.run i)⟩) (fun i => (q46 i, q48 i)) q168 q166 :);
                                                                                 have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ s _ q48
                                                                                 (@Transfer.Prog.models_empty q45.stage) q49 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (rev._proof_1 s) _ q171 :);
                                                                                 have q173 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push
                                                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Name (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Name) Bit) n) (rev s) (fun i => ⟨⟨⟨PUnit.unit, Bool × Finset (Bool × Fin (q2
                                                                                 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)⟩, Bool⟩, q46 i⟩) (fun i =>
                                                                                 !q48 i) q164 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Name Bit n (rev s)) _ q173 :); have q175 := (Transfer.tr_eq _ _ (twin
                                                                                 (ipair n s)) (ipair n (rev s)) _ _ q170 q174 :); have q178 := (fun (q176 : ShelfModel.Sample) => q0 (q2 (q45.run q176)) (q4 (q45.run q176)) (q46 q176)
                                                                                 (q48 q176) :); (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q175 q178) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q45.stage Type Bool) q180 :) :); (Transfer.discharge _ _ Name _ _ q44 q182 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q1 Type ℕ) q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q185 :)
                                                                               exact Transfer.doneClose _ _ q187); clear n s; intro capture capture n s); rfl
@[simp] theorem twin_twin (t) : twin (twin t) = t := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), ∀ (x4 : @Prod (@Prod Bool (@Prod (Finset (Bool × Fin capture)) (@Prod Bool (@Prod ((Fin capture) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _
                                                           (@HAdd.hAdd ℕ ℕ ℕ _ (x3 + x3) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ
                                                           (nat_lit 1) One.toOfNat1))))))) Bool), ((x4.1, !x4.2).1, !(x4.1, !x4.2).2) = x4 from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            let q6 := GermKit.U.standard Type
                                                            let q16 := cap + cap
                                                            let q17 := q16 + 1
                                                            let q25 := q17 + 1
                                                            let q32 := N + 1
                                                            let q37 := ProdObj Page EndPos
                                                            let q42 := ProdObj Reads Row
                                                            have q132 := fun (q51 : ShelfModel.Stage) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q51)
                                                              (@Transfer.tr_std q51 Type Bool) :); have q130 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q51 (QN 506000000) q52) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ N _ q52 (@Transfer.Prog.models_empty q51) q53 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q52 i)) q56 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :);
                                                              have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q52 i)) (@Transfer.Prog.models_empty q51) q60 :);
                                                              have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin
                                                              (q52 i))) (@Transfer.Prog.models_empty q51) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q52 i))
                                                              (@Transfer.Prog.models_empty q51) q58 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q52 i + 1) (@Transfer.Prog.models_empty q51)
                                                              (@Transfer.Prog.rep_read q51 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q51 _ _ _ _ _ _ _ q57 (@Transfer.tr_std q51 ℕ 1))) :);
                                                              have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :); have q128 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q51 (QN 503600000) q54) =>
                                                              have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q54 i + q54 i) (@Transfer.Prog.models_empty q51) (@Transfer.Prog.rep_read q51 _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q51 _ _ _ _ _ _ q54 (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ _ _ q54
                                                              (@Transfer.Prog.models_empty q51) q55) q55)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q65 (@Transfer.tr_std q51 ℕ 1) :);
                                                              have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i =>
                                                              q54 i + q54 i + 1) (@Transfer.Prog.models_empty q51) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q68 (@Transfer.tr_std q51 ℕ 1) :);
                                                              have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i =>
                                                              q54 i + q54 i + 1 + 1) (@Transfer.Prog.models_empty q51) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q54 i + q54 i + 1 + 1)) q64 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :);
                                                              have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q52 i) → Fin (q54 i + q54 i + 1 + 1)) (@Transfer.Prog.models_empty q51) q74 :);
                                                              have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q52 i + 1)) q75 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q52 i) → Fin (q54 i + q54 i + 1 + 1)) × Fin (q52 i + 1)) q56 q79 :);
                                                              have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin
                                                              (q52 i) → Fin (q54 i + q54 i + 1 + 1)) × Fin (q52 i + 1)) q63 q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :);
                                                              have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin (q52 i)) × Bool × (Fin (q52 i) → Fin (q54 i + q54 i + 1 + 1)) × Fin
                                                              (q52 i + 1)) q56 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _
                                                              (fun i => Bool × Finset (Bool × Fin (q52 i)) × Bool × (Fin (q52 i) → Fin (q54 i + q54 i + 1 + 1)) × Fin (q52 i + 1)) (@Transfer.Prog.models_empty q51) q85 :);
                                                              have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q86 (@Transfer.tr_std q51 Type Bool) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q87 :); have q127 := (fun (q89 : Reidx q51) (q90 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q52 (q89.run i))) × Bool × (Fin (q52 (q89.run i)) → Fin
                                                              (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) × Fin (q52 (q89.run i) + 1)) × Bool) (q91 : Rep q89.stage (twin t) q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ (QN 506000000) _ (fun i => q52 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q53 q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ (QN 503600000) _ (fun i => q54 (q89.run i)) q92 (Rep.reidx q55 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (Bool × Finset
                                                              (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok _ (twin t) _ q90 q93 q91 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q89.stage) (@Transfer.tr_std q89.stage Type Bool) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ Bank _ (fun i => Fin (q52 (q89.run i))) q95 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                              (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q53 q89))) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :);
                                                              have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q52 (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q97 :);
                                                              have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin
                                                              (q52 (q89.run i)))) (@Transfer.Prog.models_empty q89.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q52 (q89.run i)))
                                                              (@Transfer.Prog.models_empty q89.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q89.stage)
                                                              (Rep.reidx q53 q89))) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q54 (q89.run i) + q54 (q89.run i))
                                                              (@Transfer.Prog.models_empty q89.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q55 q89)) (Rep.reidx q55 q89))) :);
                                                              have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q102 (@Transfer.tr_std q89.stage ℕ 1) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q54 (q89.run i) + q54 (q89.run i) + 1)
                                                              (@Transfer.Prog.models_empty q89.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q105 (@Transfer.tr_std q89.stage ℕ 1) :);
                                                              have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _
                                                              (fun i => q54 (q89.run i) + q54 (q89.run i) + 1 + 1) (@Transfer.Prog.models_empty q89.stage) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :);
                                                              have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) q101 q109 :);
                                                              have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q52
                                                              (q89.run i)) → Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) (@Transfer.Prog.models_empty q89.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ q32 _ (fun i => q52 (q89.run i) + 1) (@Transfer.Prog.models_empty q89.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _
                                                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q53 q89))
                                                              (@Transfer.tr_std q89.stage ℕ 1))) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ EndPos _ (fun i => Fin (q52 (q89.run i) + 1)) q112 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :);
                                                              have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q52 (q89.run i)) → Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) × Fin (q52
                                                              (q89.run i) + 1)) q95 q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _
                                                              (fun i => Bool × (Fin (q52 (q89.run i)) → Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) × Fin (q52 (q89.run i) + 1)) q100 q118 :); have q120 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin (q52 (q89.run i))) × Bool × (Fin (q52
                                                              (q89.run i)) → Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) × Fin (q52 (q89.run i) + 1)) q95 q120 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q52 (q89.run i))) × Bool × (Fin (q52
                                                              (q89.run i)) → Fin (q54 (q89.run i) + q54 (q89.run i) + 1 + 1)) × Fin (q52 (q89.run i) + 1)) (@Transfer.Prog.models_empty q89.stage) q122 :);
                                                              have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q123 (@Transfer.tr_std q89.stage Type Bool) :); have q125 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => ρ.1.2 × ρ.2) _ _ q124 :); have q126 := (@Transfer.Prog.fits q89.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin
                                                              (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.1.2) × Bool × (Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) × Fin (ρ.1.1.2 + 1)) × Bool)
                                                              (fun ρ => (ρ.2.1, !ρ.2.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin
                                                              (ρ.1.2 + 1)) × Bool) Tok (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000))
                                                              (QN 503600000)) (twin t)) Tok (fun i => ⟨⟨⟨PUnit.unit, q52 (q89.run i)⟩, q54 (q89.run i)⟩, q90 i⟩) q94 q125 :); (Transfer.doneBase q89.stage _ q126 :) :);
                                                              (Transfer.discharge _ _ Tok _ _ q88 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℕ) q128 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℕ) q130 :)
                                                            have q214 := fun (q133 : ShelfModel.Stage) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q133)
                                                              (@Transfer.tr_std q133 Type Bool) :); have q212 := (fun (q134 : ShelfModel.Sample → ℕ) (q135 : Rep q133 (QN 506000000) q134) => have q139 := (Transfer.Prog.models_push _
                                                              (fun ρ => ℕ) (fixed ℕ) _ N _ q134 (@Transfer.Prog.models_empty q133) q135 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :);
                                                              have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q134 i)) q138 q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q134 i)) (@Transfer.Prog.models_empty q133) q142 :);
                                                              have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin
                                                              (q134 i))) (@Transfer.Prog.models_empty q133) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q134 i))
                                                              (@Transfer.Prog.models_empty q133) q140 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q134 i + 1) (@Transfer.Prog.models_empty q133)
                                                              (@Transfer.Prog.rep_read q133 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q133 _ _ _ _ _ _ _ q139 (@Transfer.tr_std q133 ℕ 1))) :);
                                                              have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q158 :); have q210 := (fun (q136 : ShelfModel.Sample → ℕ) (q137 : Rep q133 (QN 503600000) q136) =>
                                                              have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q136 i + q136 i) (@Transfer.Prog.models_empty q133) (@Transfer.Prog.rep_read q133 _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q133 _ _ _ _ _ _ q136 (@Transfer.Prog.models_push q133 (PUnit.{1}) _ _ _ _ _ q136
                                                              (@Transfer.Prog.models_empty q133) q137) q137)) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q147 (@Transfer.tr_std q133 ℕ 1) :);
                                                              have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _
                                                              (fun i => q136 i + q136 i + 1) (@Transfer.Prog.models_empty q133) q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q150
                                                              (@Transfer.tr_std q133 ℕ 1) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q151 :); have q153 := (Transfer.Prog.models_push _
                                                              (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q136 i + q136 i + 1 + 1) (@Transfer.Prog.models_empty q133) q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              Fin ρ.2) _ _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q136 i + q136 i + 1 + 1)) q146 q154 :);
                                                              have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q134 i) → Fin
                                                              (q136 i + q136 i + 1 + 1)) (@Transfer.Prog.models_empty q133) q156 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin
                                                              (q134 i + 1)) q157 q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _
                                                              (fun i => (Fin (q134 i) → Fin (q136 i + q136 i + 1 + 1)) × Fin (q134 i + 1)) q138 q161 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q162 :);
                                                              have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q134 i) → Fin (q136 i + q136 i + 1 + 1)) × Fin (q134 i + 1)) q145 q163 :);
                                                              have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin
                                                              (q134 i)) × Bool × (Fin (q134 i) → Fin (q136 i + q136 i + 1 + 1)) × Fin (q134 i + 1)) q138 q165 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q166 :);
                                                              have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q134 i)) × Bool × (Fin (q134 i) → Fin (q136 i + q136 i + 1 + 1)) × Fin
                                                              (q134 i + 1)) (@Transfer.Prog.models_empty q133) q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q168
                                                              (@Transfer.tr_std q133 Type Bool) :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q169 :); have q209 := (fun (q171 : Reidx q133)
                                                              (q172 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q134 (q171.run i))) × Bool × (Fin (q134 (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) × Fin
                                                              (q134 (q171.run i) + 1)) × Bool) (q173 : Rep q171.stage t q172) => have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q134
                                                              (q171.run i)) (@Transfer.Prog.models_empty q171.stage) (Rep.reidx q135 q171) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i =>
                                                              q136 (q171.run i)) q174 (Rep.reidx q137 q171) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin
                                                              (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok _ t _ q172 q175 q173 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
                                                              (@Transfer.Prog.models_empty q171.stage) (@Transfer.tr_std q171.stage Type Bool) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q134
                                                              (q171.run i))) q177 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage)
                                                              (Rep.reidx q135 q171))) :); have q179 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ Pairing _ (fun i => Bool × Fin (q134 (q171.run i))) (@Transfer.Prog.models_empty q171.stage) q179 :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              Finset ρ.2) _ _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q134 (q171.run i))))
                                                              (@Transfer.Prog.models_empty q171.stage) q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q134 (q171.run i)))
                                                              (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage)
                                                              (Rep.reidx q135 q171))) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q136 (q171.run i) + q136 (q171.run i))
                                                              (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage) (Rep.reidx q137 q171)) (Rep.reidx q137 q171))) :);
                                                              have q185 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q184 (@Transfer.tr_std q171.stage ℕ 1) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q136 (q171.run i) + q136 (q171.run i) + 1)
                                                              (@Transfer.Prog.models_empty q171.stage) q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q187 (@Transfer.tr_std q171.stage ℕ 1) :);
                                                              have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _
                                                              (fun i => q136 (q171.run i) + q136 (q171.run i) + 1 + 1) (@Transfer.Prog.models_empty q171.stage) q189 :); have q191 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              Fin ρ.2) _ _ q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) q183 q191 :);
                                                              have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q134
                                                              (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) (@Transfer.Prog.models_empty q171.stage) q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ q32 _ (fun i => q134 (q171.run i) + 1) (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _
                                                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage) (Rep.reidx q135 q171))
                                                              (@Transfer.tr_std q171.stage ℕ 1))) :); have q196 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ EndPos _ (fun i => Fin (q134 (q171.run i) + 1)) q194 q196 :); have q198 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q197 :);
                                                              have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q134 (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) × Fin (q134
                                                              (q171.run i) + 1)) q177 q198 :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ Row _ (fun i => Bool × (Fin (q134 (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) × Fin (q134 (q171.run i) + 1)) q182 q200 :);
                                                              have q202 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin
                                                              (q134 (q171.run i))) × Bool × (Fin (q134 (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) × Fin (q134 (q171.run i) + 1)) q177 q202 :);
                                                              have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset
                                                              (Bool × Fin (q134 (q171.run i))) × Bool × (Fin (q134 (q171.run i)) → Fin (q136 (q171.run i) + q136 (q171.run i) + 1 + 1)) × Fin (q134 (q171.run i) + 1))
                                                              (@Transfer.Prog.models_empty q171.stage) q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q205
                                                              (@Transfer.tr_std q171.stage Type Bool) :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q206 :); have q208 := (@Transfer.Prog.fits q171.stage
                                                              ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) (fun ρ => (Bool × Finset
                                                              (Bool × Fin ρ.1.1.2) × Bool × (Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) × Fin (ρ.1.1.2 + 1)) × Bool) (fun ρ => (ρ.2.1, !ρ.2.2)) (Transfer.Prog.push
                                                              ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok (Transfer.Prog.push
                                                              ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) t) Tok (fun i =>
                                                              ⟨⟨⟨PUnit.unit, q134 (q171.run i)⟩, q136 (q171.run i)⟩, q172 i⟩) q176 q207 :); (Transfer.doneBase q171.stage _ q208 :) :); (Transfer.discharge _ _ Tok _ _ q170 q209 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 Type ℕ) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 Type ℕ) q212 :)
                                                            have q231 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                              (@Transfer.tr_std q1 Type Bool) :); have q229 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :);
                                                              have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q13 :);
                                                              have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℕ 1)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ q32 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q227 := (fun
                                                              (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                                              (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) q5) :);
                                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _
                                                              (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q1 ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q20 :);
                                                              have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 i + q4 i + 1) (@Transfer.Prog.models_empty q1) q21 :);
                                                              have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q1 ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 i + q4 i + 1 + 1)
                                                              (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) q6 _ Cell _ (fun i => Fin (q4 i + q4 i + 1 + 1)) q15 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
                                                              have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) (@Transfer.Prog.models_empty q1) q29 :);
                                                              have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 i + 1)) q30 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q36 :);
                                                              have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin
                                                              (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q14 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
                                                              have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin
                                                              (q2 i + 1)) q7 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i =>
                                                              Bool × Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q44 :);
                                                              have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q45 (@Transfer.tr_std q1 Type Bool) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q46 :); have q226 := (fun (q48 : Reidx q1) (q49 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q2 (q48.run i))) × Bool × (Fin (q2 (q48.run i)) → Fin (q4
                                                              (q48.run i) + q4 (q48.run i) + 1 + 1)) × Fin (q2 (q48.run i) + 1)) × Bool) (q50 : Rep q48.stage t q49) => have q215 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                              (QN 506000000) _ (fun i => q2 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q3 q48) :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                              (QN 503600000) _ (fun i => q4 (q48.run i)) q215 (Rep.reidx q5 q48) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => (Bool × Finset
                                                              (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok _ t _ q49 q216 q50 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (Transfer.doneClose _ _ q214) _ q217 :); have q219 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => (Bool × Finset
                                                              (Bool × Fin ρ.1.2) × Bool × (Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) × Fin (ρ.1.2 + 1)) × Bool) Tok (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) (twin t) (fun i => ⟨⟨PUnit.unit, q2 (q48.run i)⟩, q4 (q48.run i)⟩)
                                                              (fun i => ((q49 i).1, !(q49 i).2)) q216 q218 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q132) _ q219 :); have q221 := (Transfer.tr_eq _ _ (twin
                                                              (twin t)) _ _ _ q220 q50 :); have q224 := (fun (q222 : ShelfModel.Sample) => q0 (q2 (q48.run q222)) (q4 (q48.run q222)) (q49 q222) :); (Transfer.doneBase q48.stage _
                                                              (Transfer.finish _ _ q221 q224) :) :); (Transfer.discharge _ _ Tok _ _ q47 q226 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q227 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q229 :)
                                                            exact Transfer.doneClose _ _ q231); clear t; intro capture capture t); simp

theorem duo (d : Deck E) (t) : d.bay.Wave (d.tok t) (d.tok (twin t)) := by
  rw [show t = ipair (ifst t) (isnd t) by (suffices q0 : ∀ (capture : ℕ), ∀ (x9 : ℕ), ∀ (x10 : @Prod (@Prod Bool (@Prod (Finset (Bool × Fin capture)) (@Prod Bool (@Prod ((Fin capture) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (x9 + x9)
                                             (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ
                                             (nat_lit 1) One.toOfNat1))))))) Bool), x10 = (x10.1, x10.2) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q6 := GermKit.U.standard Type
                                              let q16 := cap + cap
                                              let q17 := q16 + 1
                                              let q25 := q17 + 1
                                              have q95 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
                                                have q93 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) q7 q9 :);
                                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 i))
                                                (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _
                                                (fun i => Finset (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i))
                                                (@Transfer.Prog.models_empty q1) q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8
                                                (@Transfer.tr_std q1 ℕ 1)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q31 :);
                                                have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q91 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) =>
                                                have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
                                                (@Transfer.Prog.models_empty q1) q5) q5) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q18 :);
                                                have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q1 ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 i + q4 i + 1) (@Transfer.Prog.models_empty q1) q21 :);
                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q1 ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4 i + q4 i + 1 + 1)
                                                (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i =>
                                                Fin (q4 i + q4 i + 1 + 1)) q15 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _
                                                (fun i => Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) (@Transfer.Prog.models_empty q1) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin
                                                (q2 i + 1)) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Page EndPos) _
                                                (fun i => (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
                                                have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q14 q37 :);
                                                have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Reads Row) _ (fun i => Finset (Bool × Fin
                                                (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1)) q7 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
                                                have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q2 i)) × Bool × (Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) × Fin (q2 i + 1))
                                                (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q42 (@Transfer.tr_std q1 Type Bool) :);
                                                have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q90 := (fun (q45 : Reidx q1) (q46 : (i : ShelfModel.Sample) → (Bool × Finset (Bool × Fin (q2
                                                (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) × Bool) (q47 : Rep q45.stage t q46) =>
                                                have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q45.stage) (@Transfer.tr_std q45.stage Type Bool) :);
                                                have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q45.run i))) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q2 q3 q45))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
                                                have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2 (q45.run i))) (@Transfer.Prog.models_empty q45.stage) q50 :);
                                                have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Reads _ (fun i => Finset (Bool × Fin (q2
                                                (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q45.run i)))
                                                (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage)
                                                (@Rep.reidx q1 _ _ _ q2 q3 q45))) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q4 q5 q45)) (@Rep.reidx q1 _ _ _ q4 q5 q45)) :);
                                                have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q4 (q45.run i) + q4 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) q55 :);
                                                have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q56 (@Transfer.tr_std q45.stage ℕ 1) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q4 (q45.run i) + q4 (q45.run i) + 1)
                                                (@Transfer.Prog.models_empty q45.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q59 (@Transfer.tr_std q45.stage ℕ 1) :);
                                                have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q17 1) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q4
                                                (q45.run i) + q4 (q45.run i) + 1 + 1) (@Transfer.Prog.models_empty q45.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q62 :);
                                                have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Cell _ (fun i => Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) q54 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Page _ (fun i => Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1))
                                                (@Transfer.Prog.models_empty q45.stage) q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx q1 _ _ _ q2 q3 q45)) (@Transfer.tr_std q45.stage ℕ 1)) :);
                                                have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q2 (q45.run i) + 1) (@Transfer.Prog.models_empty q45.stage) q67 :);
                                                have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ EndPos _ (fun i => Fin (q2 (q45.run i) + 1)) q66 q69 :);
                                                have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Page EndPos) _ (fun i => (Fin (q2
                                                (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q48 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q72 :);
                                                have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Row _ (fun i => Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2
                                                (q45.run i) + 1)) q53 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Reads Row) _
                                                (fun i => Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) q48 q75 :);
                                                have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Name _ (fun i => Bool × Finset (Bool × Fin (q2
                                                (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)) (@Transfer.Prog.models_empty q45.stage) q77 :);
                                                have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q78 (@Transfer.tr_std q45.stage Type Bool) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (@ifst._proof_1 Name Bit t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ q46 q79 q47) :); have q81 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                ρ.1.2) Name (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Name) Bit) (ifst t) (fun i =>
                                                ⟨⟨PUnit.unit, Bool × Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)⟩, Bool⟩) (fun i =>
                                                (q46 i).1) q79 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Name Bit t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ q46 q79 q47) :);
                                                have q83 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                ρ.1.2) Name (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Name) Bit) (ifst t)) (isnd t) (fun i =>
                                                ⟨⟨⟨PUnit.unit, Bool × Finset (Bool × Fin (q2 (q45.run i))) × Bool × (Fin (q2 (q45.run i)) → Fin (q4 (q45.run i) + q4 (q45.run i) + 1 + 1)) × Fin (q2 (q45.run i) + 1)⟩, Bool⟩, (q46 i).1⟩)
                                                (fun i => (q46 i).2) q81 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Name Bit (ifst t) (isnd t)) _ q83 :); have q85 := (Transfer.tr_eq _ _ _ (ipair (ifst t)
                                                (isnd t)) _ _ q47 q84 :); have q88 := (fun (q86 : ShelfModel.Sample) => q0 (q2 (q45.run q86)) (q4 (q45.run q86)) (q46 q86) :); (Transfer.doneBase q45.stage _
                                                (Transfer.finish _ _ q85 q88) :) :); (Transfer.discharge _ _ Tok _ _ q44 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q93 :)
                                              exact Transfer.doneClose _ _ q95); clear t; intro capture capture t); rfl,twin_pair]
  exact d.wave ..

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
