-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Drift
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Shift
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Signal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem cost_move (i : Time) (w) (p : HPerm Col)
    (fix : ∀ j, j ∈ past (hval i) → p j = j)
    (S T) :
    let y := Y (hval i) w
    |d2 (y S) (y T) - d2 (y (himage p S)) (y (himage p T))| ≤ r / G.res cols := by
  have m : hval i ≤ rounds := by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                       (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin rounds) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 rounds i) _ q8 :);
                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                       (fixed ℕ) _ rounds _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2
                                       (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Time _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                       (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                     exact Transfer.doneClose _ _ q20); clear i fix; intro capture i); exact i.isLt.le
  intro y
  let q := act (ren p)
  let z U := y (himage p U)
  have ly : Legal Y := h.legal
  have u := h.root_le
  have via := via_soft (lx := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto S I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto T I))
    (lz := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (ly J) (legal_auto (hval i) J)) (legal_auto w J)) (legal_auto (himage p S) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty World) World) q) J) ‹Plot x›))) (lw := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (ly J) (legal_auto (hval i) J)) (legal_auto w J)) (legal_auto
                                                                                              (himage p T) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
    ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) q) J) ‹Plot x›))) (
                        show 0 < (G.res cols)^4 by (set_option backward.isDefEq.respectTransparency false in
                                                    let qq2 : (Hy ℝ) := hnatCast cols
                                                    have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                    let qq6 := Tropic.Step.one qq5
                                                    let qq8 := Slack 700000000
                                                    have qq10 := fun (qq7 : Tropic.Good qq5 false false qq8) => @Iff.mp (0 < qq8) (¬Tropic.Good qq5 true true qq8) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq8) (@And.left _ _
                                                      (@Slack_growth _)) (Tropic.Step.of_zero qq5 qq8 true qq7)
                                                    have qq11 := Tropic.Step.cmp_link qq5 (Scale.v root) qq8 qq6 (@And.right _ _ (@SlackS_cmp _)) qq10
                                                    let qq12 := Scale.R.val (Scale.res G qq2)
                                                    let qq13 := qq2 - qq12
                                                    let qq14 := Tropic.Step.cost qq5 (hnatCast Current.base)
                                                    let qq15 : (Hy ℝ) := hnatCast Current.base ^ 100
                                                    let qq16 := Tropic.Step.cost qq5 (Scale.v root)
                                                    have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let qq18 : (Tropic.Basis qq5) := { base := 409, env := Tropic.fork qq5 6 (Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq13) (Tropic.fork qq5 1 (fun h => qq6) fun h => qq14))
                                                                                         (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => hnatCast Current.base) fun h => qq15) (Tropic.fork qq5 5 (fun h => qq2) fun h =>
                                                                                         Tropic.Op.sub qq5 qq2 qq15))) (Tropic.fork qq5 10 (Tropic.fork qq5 8 (Tropic.fork qq5 7 (fun h => Tropic.Op.sub qq5 (hnatCast Current.base) qq8)
                                                      fun h => qq8) (Tropic.fork qq5 9 (fun h => qq16) fun h => Scale.v root)) (Tropic.fork qq5 12 (Tropic.fork qq5 11 (fun h => 2) fun h => Tropic.Op.sub qq5 2 (Scale.v root))
                                                      (Tropic.fork qq5 13 (fun h => Tropic.Step.cost qq5 qq8) fun h => qq12))) }
                                                    have qq19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl)
                                                    have qq20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq19)
                                                    have qq21 := Tropic.spot_intro qq5 qq18 3 (hnatCast Current.base) 409 rfl rfl
                                                    let qq23 := Tropic.Step.two qq5
                                                    have qq25 := @Iff.mp _ (¬Tropic.Cmp qq5 (Q 509999999) qq8 qq6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                    have qq26 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ qq19)
                                                    have qq31 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ qq19
                                                    have qq33 := fun (qq24 : Tropic.Cmp qq5 qq23 (Tropic.Step.cost qq5 qq8) qq6) => have qq27 := (Tropic.Mag.plus _ _ _ _ qq26 _ (@Tropic.Mag.weak qq5 qq18 _ qq23 _ _
                                                      (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) qq24 (@Tropic.Step.cmp_link qq5 qq23 qq8 _ (@Tropic.Step.cost_lb qq5 qq8) qq10)
                                                      (@Tropic.Mag.twoMark qq5 _)) :); have qq28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) _ qq27 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :);
                                                      have qq29 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq28 :); have qq30 := (Tropic.Mag.plus _ _ _ _ qq29 _ (@Tropic.Mag.weak qq5 qq18 _ qq23 qq8 _
                                                      (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) (@Tropic.Step.cost_lb qq5 qq8) qq10 (@Tropic.Mag.twoMark qq5 _)) :);
                                                      have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) qq25 qq11 _
                                                      (Tropic.Mag.plus _ _ _ _ qq31 _ qq30) (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ qq32 :)
                                                    have qq34 := Tropic.Mag.ofUnit _ _ qq23 _ (Tropic.Mag.negUnit _ _ _ qq19)
                                                    have qq37 := fun (qq35 : Tropic.Good qq5 false false qq14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq35)
                                                    have qq43 := Tropic.Lin.ofZero _ _ true qq8 _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 _ _ (@Tropic.spot_intro qq5 qq18 7 _ 409 rfl rfl) qq8 _
                                                      (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) _ _ qq21 (@Tropic.Op.subRow qq5 _ qq8)))
                                                    have qq44 := Tropic.spot_intro qq5 qq18 7 (Tropic.Op.sub qq5 (hnatCast Current.base) qq8) 409 rfl rfl
                                                    have qq45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ qq8) base_cast)
                                                    have qq48 := fun (qq42 : ¬Tropic.Cmp qq5 qq23 qq8 (hnatCast Current.base)) => have qq46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))
                                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ qq21 qq42) (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq44 qq45) :);
                                                      (Tropic.Lin.finish qq5 qq18 true qq8 true (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Pack.spot (Nat.pow 409 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 409 3))) (Tropic.Pack.spot (Nat.pow 409 7)))) (Tropic.Lin.plus _ _ _ _ _ qq43 _ qq46) 0 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) (@Iff.mp _ _
                                                      (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq8) (@And.left _ _ (@Slack_growth _))) :)
                                                    have qq49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq10
                                                    have qq50 := Tropic.Mag.weak _ _ _ qq23 _ _ qq21 _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) (Tropic.Step.cost_lb qq5 (hnatCast Current.base)) qq49 (Tropic.Mag.rootMark qq5 qq23)
                                                    have qq51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) _ _ qq21 (Classical.byContradiction qq48) qq10 (Tropic.Mag.rootMark qq5 qq23)
                                                    have qq57 := fun (qq22 : Tropic.Cmp qq5 qq23 qq14 qq6) => have qq38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) qq22 qq37 (Tropic.Mag.rootMark qq5 qq23) :); have qq39 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) _
                                                      (Tropic.Mag.plus _ _ _ _ qq34 _ qq38) (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); have qq40 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) qq39 :);
                                                      have qq41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 qq18 qq23 qq23 _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq8 _ (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl)
                                                      (@Tropic.Step.cost_ub qq5 qq8 qq33) (@Tropic.Step.cmp_link qq5 qq23 qq8 _ (@Tropic.Step.cost_lb qq5 qq8) qq10) (@Tropic.Mag.rootMark qq5 qq23)) _ qq40 :);
                                                      have qq52 := (Tropic.Mag.plus _ _ _ _ qq41 _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq51) :); have qq53 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) _ qq52
                                                      (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); have qq54 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq53 :); have qq55 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.ofUnit _ _ qq23 _ qq19) _ qq54 :); have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) _ _
                                                      (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq33 qq11 _ qq55 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ qq56 :)
                                                    have qq58 := Tropic.Mag.weak _ _ _ qq23 _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) _ _ qq21 (Tropic.Step.cost_ub _ _ qq57) qq37 (Tropic.Mag.twoMark qq5 (Scale.v G))
                                                    have qq59 := Tropic.spot_intro qq5 qq18 10 (Scale.v root) 409 rfl rfl
                                                    have qq61 := Tropic.Lin.ofZero _ _ true qq6 _ (@Tropic.Lin.rzPlus qq5 qq18 _ (@Tropic.Lin.rscale qq5 qq18 _ _ (@Tropic.spot_intro qq5 qq18 11 _ 409 rfl rfl) qq6 _
                                                      (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) 1 2 (@Tropic.Op.castRow qq5 2)) _ (@Tropic.Lin.radd qq5 qq18 _ _ (@Tropic.spot_intro qq5 qq18 12 _ 409 rfl rfl) _ _ qq59 _ _
                                                      (@Tropic.spot_intro qq5 qq18 11 _ 409 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                    have qq62 := Tropic.spot_intro qq5 qq18 12 (Tropic.Op.sub qq5 2 (Scale.v root)) 409 rfl rfl
                                                    have qq63 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 (Scale.v root))) (Tropic.Op.leSub qq5 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                    have qq66 := fun (qq60 : ¬Tropic.Promo qq5 true qq6 (Scale.v root)) => have qq64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10)))
                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq59 qq60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq62 qq63) :);
                                                      (Tropic.Lin.finish qq5 qq18 true qq6 true (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 409 12)) (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))))) (Tropic.Lin.plus _ _ _ _ _ qq61 _ qq64) 1 (@Tropic.checked qq5 qq18 _ 409 rfl rfl)
                                                         (Tropic.Step.pos_one qq5) :)
                                                    have qq67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq66)
                                                    have qq68 := Tropic.Mag.weak _ _ _ _ _ _ qq59 _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) u (Tropic.Step.cmp_link _ qq23 _ _ qq67 qq11) (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                    have qq72 := fun (qq70 : Tropic.Good qq5 false false qq16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq70)
                                                    have qq81 := fun (qq69 : Tropic.Cmp qq5 qq23 qq16 qq6) => have qq73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 9 qq16 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) qq69 qq72 (Tropic.Mag.rootMark qq5 qq23) :); have qq74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq18 9 qq16 409 rfl rfl) _
                                                      (Tropic.Mag.plus _ _ _ _ qq34 _ qq73) (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); have qq75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) qq10 qq74 :); have qq76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 qq18 qq23 qq23 _ _
                                                      (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq8 _ (Tropic.spot_intro qq5 qq18 8 qq8 409 rfl rfl) (@Tropic.Step.cost_ub qq5 qq8 qq33) (@Tropic.Step.cmp_link qq5 qq23 qq8 _
                                                      (@Tropic.Step.cost_lb qq5 qq8) qq10) (Tropic.Mag.rootMark qq5 qq23)) _ qq75 :); have qq77 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) _
                                                      (Tropic.Mag.plus _ _ _ _ qq34 _ qq76) (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); have qq78 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq77 :);
                                                      have qq79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq19) _ qq78 :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) _ _
                                                      (@Tropic.spot_intro qq5 qq18 13 _ 409 rfl rfl) qq33 qq11 _ qq79 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ qq80 :)
                                                    have qq82 := Tropic.Mag.weak _ _ _ qq23 _ _ (Tropic.spot_intro qq5 qq18 9 qq16 409 rfl rfl) _ _ qq59 (Tropic.Step.cost_ub _ _ qq81) qq72 (Tropic.Mag.twoMark qq5 (Scale.v G))
                                                    have qq83 := Tropic.Mag.plus _ _ _ _ qq20 _ (Tropic.Mag.plus _ _ _ _ qq68 _ qq82)
                                                    have qq84 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq18 9 qq16 409 rfl rfl) _ qq83 (@Tropic.checked qq5 qq18 _ 409 rfl rfl)
                                                    have qq85 := Tropic.Mag.weak _ _ _ _ _ _ qq21 _ _ (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) (@And.right _ _ root_cmp) qq49 qq84
                                                    have qq86 := Tropic.Mag.plus _ _ _ _ qq20 _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq85)
                                                    have qq87 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 2 _ 409 rfl rfl) _ qq86 (@Tropic.checked qq5 qq18 _ 409 rfl rfl)
                                                    have qq88 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl) qq87
                                                    have qq89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ (@Tropic.spot_intro qq5 _ 1 qq6 409 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ qq88 100)
                                                    have qq92 := Tropic.spot_intro qq5 qq18 6 (Tropic.Op.sub qq5 qq2 qq15) 409 rfl rfl
                                                    have qq93 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 qq15) cols_cast)
                                                    have qq98 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 _ _ qq92 qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) qq2 _
                                                      (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq15)))
                                                    have qq100 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 qq15) cols_cast)
                                                    have qq104 := fun (qq102 : Tropic.Good qq5 true true qq15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq5 _ qq15 99 rfl)
                                                      (@Tropic.Step.sign_zero qq5 qq15 (@Tropic.Step.pow_even qq5 _ qq15 50 rfl) qq102))
                                                    have qq106 := fun (qq97 : ¬Tropic.Cmp qq5 qq23 qq15 qq2) => have qq99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) qq97 :);
                                                      have qq101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) qq99 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq92 qq100) :);
                                                      (Tropic.Lin.finish qq5 qq18 true qq15 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 409 5))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ qq98 _ qq101) 0 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) qq104 :)
                                                    have qq109 := fun (qq107 : Tropic.Good qq5 false false qq15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq10 (@Iff.mp _ _
                                                      (@Tropic.Step.pow_zero_link qq5 _ qq15 99 rfl) qq107)
                                                    have qq112 := fun (qq96 : Tropic.Good qq5 true true qq2) => have qq110 := (Tropic.Step.sign_zero qq5 qq2 (trop_hnatCast cols) qq96 :);
                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq106) qq109 qq110 :)
                                                    have qq114 := fun (qq90 : ¬Tropic.Cmp qq5 qq23 qq2 qq15) => have qq91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) qq90 :);
                                                      have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) qq91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6)))
                                                      (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq92 qq93) :); have qq95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq18 _ qq2 _ (@Tropic.Lin.radd qq5 qq18 _ _
                                                      (@Tropic.spot_intro qq5 qq18 6 _ 409 rfl rfl) qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl)
                                                      (@Tropic.Op.subRow qq5 qq2 qq15))) _ qq94 :); (Tropic.Lin.finish qq5 qq18 true qq2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl)
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4)))
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4)))
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))))) qq95 0 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) qq112 :)
                                                    have qq115 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq106) qq109
                                                    have qq116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) (Classical.byContradiction qq114) qq115
                                                      (Tropic.Mag.twoMark qq5 (Scale.v G))
                                                    have qq117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq18 _ _ (@Tropic.Mag.ofPow qq5 qq18 _ _ qq21 qq15 _ (@Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) 100 rfl qq49)) _ qq116
                                                    have qq118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq5 qq18 _ _ (@Tropic.Mag.weak qq5 qq18 _ qq23 _ _ qq21 qq14 _ (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl)
                                                      (Tropic.Step.cost_lb qq5 (hnatCast Current.base)) qq49 (Tropic.Mag.twoMark qq5 (Scale.v G))) 100) _ qq117
                                                    have qq120 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v G) qq2 qq6) => have qq119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 1 qq6 409 rfl rfl) _ _
                                                      (@Tropic.spot_intro qq5 _ 5 qq2 409 rfl rfl) qq3 qq11 _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq118) (@Tropic.checked qq5 qq18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ qq119 :)
                                                    have qq121 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq120)
                                                    have qq122 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq6 qq13) (@Iff.refl _) qq121
                                                    have qq124 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq18 0 qq13 409 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 14 qq12 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) (Tropic.Op.subRow qq5 qq2 qq12)
                                                    have qq125 := Tropic.Lin.rzPlus _ _ _ qq124 _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 _ _ qq92 qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) qq2 _
                                                      (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq15)))
                                                    let qq127 := qq12 ^ 4
                                                    have qq139 := Tropic.Mag.plus _ _ _ _ qq20 _ (@Tropic.Mag.plus qq5 qq18 _ _ (@Tropic.Mag.times qq5 qq18 _ _ (@Tropic.Mag.scaleLB qq5 qq18 _ _ _
                                                      (Tropic.spot_intro qq5 qq18 2 qq14 409 rfl rfl)) 100) _ (@Tropic.Mag.times qq5 qq18 _ _ qq58 100))
                                                    have qq140 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) (Classical.byContradiction qq106) qq109
                                                      (Tropic.Mag.twoMark qq5 (Scale.v G))
                                                    have qq146 := Tropic.checked qq5 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))))
                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) 1))) 409 rfl rfl
                                                    have qq151 := Tropic.checked qq5 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 409 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 409 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))))) 409 rfl rfl
                                                    have qq153 := fun (qq1 : (¬0 < Scale.res G qq2 ^ 4 :)) => have qq129 := (fun (qq126 : ¬Tropic.Good qq5 true true qq127) => qq1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                                                      (@Tropic.Op.ltNot qq5 _ qq127) qq126)) :); have qq130 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.pow_even qq5 qq12 _ 2 rfl) (Classical.byContradiction qq129) :); have qq131 := (@Iff.mp
                                                      (Tropic.Good qq5 false false qq127) (Tropic.Good qq5 false false qq12) (@Tropic.Step.pow_zero_link qq5 qq12 _ 3 rfl) qq130 :); have qq132 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _
                                                      (Tropic.spot_intro qq5 qq18 14 qq12 409 rfl rfl) (Tropic.Step.of_zero qq5 qq12 true qq131) :); have qq133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq125)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) qq132 :); have qq137 := (fun (qq123 : ¬Tropic.Promo qq5 true qq15 qq13) => have qq134 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                      (Tropic.spot_intro qq5 qq18 0 qq13 409 rfl rfl) qq123 :); have qq135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) qq134 (Tropic.Pack.spot
                                                      (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq92 qq100) :); (Tropic.Lin.finish qq5 qq18 true qq15 true (Tropic.Pack.spot (Nat.pow 409 4))
                                                      (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0))
                                                      (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6))
                                                      (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 409 0))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ qq133 _ qq135) 0 (@Tropic.checked qq5 qq18 _ 409 rfl rfl) qq104 :) :);
                                                      have qq138 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq137) :); have qq142 := (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq5 qq18 14 qq12 409 rfl rfl)
                                                      (Tropic.Step.of_zero qq5 qq12 true qq131) :); have qq148 := (fun (qq141 : ¬Tropic.Cmp qq5 qq23 qq2 qq13) => have qq143 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                      (Tropic.spot_intro qq5 qq18 0 qq13 409 rfl rfl) qq141 :); have qq144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) qq142 (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 409 0))) qq143 :); have qq145 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq18 _ qq2 _ qq124) _ qq144 :); (Tropic.Lin.finish qq5 qq18 true qq2 true
                                                      (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0))
                                                      (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 409 0))))) qq145 0 qq146 qq112 :) :); have qq149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 5 qq2 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 0 qq13 409 rfl rfl) (Classical.byContradiction qq148) qq115 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq150 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.ofUnit qq5 qq18 _ _ (@Tropic.Mag.negUnit qq5 qq18 _ (@Tropic.Mag.ofPow qq5 qq18 _ _ qq21 qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 409 rfl rfl) 100 rfl qq49))) _
                                                      (Tropic.Mag.plus _ _ _ _ qq140 _ qq149) :); have qq152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 0 qq13 409 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq18 1 qq6 409 rfl rfl) qq122 (Tropic.Step.cmp_link _ qq23 _ _ qq138 qq109) _ (Tropic.Mag.plus _ _ _ _ qq139 _ qq150) qq151 :); (Tropic.Mag.finish _ _ qq152 :)
                                                    exact Classical.byContradiction qq153)) (y S) (y T)
    (fun j => z S (q j)) (fun j => z T (q j))
  rw [compose (lx := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (himage p S) I))
    (ly := by exact fun I => Plot.app (Plot.app (Plot.app (ly I) (legal_auto (hval i) I)) (legal_auto w I)) (legal_auto (himage p T) I)) _ _ _] at via
  refine via.trans (le_trans
    (add_le_add
      (div_le_div_of_nonneg_right
        (add_le_add (h.diam m w S T) (h.diam m w (himage p S) (himage p T)))
        (by positivity))
      (mul_le_mul_of_nonneg_left
        (add_le_add (h.renamed m w S p fix) (h.renamed m w T p fix)) (by positivity))) ?_)
  unfold dust; (set_option backward.isDefEq.respectTransparency false in
                let qq2 : (Hy ℝ) := hnatCast cols
                let qq3 := Scale.res G qq2
                let qq4 := qq3 ^ 2 * r
                let qq5 := qq4 + qq4
                let qq6 := qq3 ^ 4
                let qq7 := qq5 / qq6
                have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                let qq9 := 3 * (r / qq3 ^ 8)
                let qq10 := qq9 + qq9
                let qq11 := qq6 * qq10
                have qq13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let qq14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq13 }
                let qq15 := Tropic.Step.one qq14
                let qq17 := Slack 700000000
                let qq18 := Tropic.Step.zero qq14
                have qq20 := fun (qq16 : Tropic.Good qq14 false false qq17) => @Iff.mp (0 < qq17) (¬Tropic.Good qq14 true true qq17) (Tropic.Op.ltNot qq14 qq18 qq17) (@And.left _ _ (@Slack_growth _))
                  (Tropic.Step.of_zero qq14 qq17 true qq16)
                have qq21 := Tropic.Step.cmp_link qq14 (Scale.v root) qq17 qq15 (@And.right _ _ (@SlackS_cmp _)) qq20
                let qq22 := Scale.R.val qq3
                let qq23 := qq2 - qq22
                let qq24 := Tropic.Step.cost qq14 (hnatCast Current.base)
                let qq25 : (Hy ℝ) := hnatCast Current.base ^ 100
                let qq26 := Tropic.Step.cost qq14 (Scale.v root)
                have qq27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let qq28 := Scale.R.val (qq3 ^ 2) * Scale.R.val r
                let qq29 := Scale.R.val qq4
                let qq30 := qq29 + qq29
                let qq31 := qq22 ^ 2
                let qq32 := qq22 ^ 4
                let qq33 := Scale.R.val qq6
                let qq34 := Scale.R.val qq5 / qq33
                let qq35 := Tropic.Op.inv qq14 qq22
                let qq36 := Scale.R.val r / qq22
                let qq37 := qq22 ^ 8
                let qq38 := Scale.R.val r / Scale.R.val (qq3 ^ 8)
                let qq39 := Scale.R.val qq9
                let qq40 := qq39 + qq39
                let qq41 := @Tropic.Basis.mk qq14 (nat_lit 1841) (@Tropic.fork qq14 (nat_lit 15) (Tropic.fork qq14 7 (Tropic.fork qq14 3 (Tropic.fork qq14 1 (Tropic.fork qq14 0 (fun h => qq23) fun h => qq15) (Tropic.fork qq14 2 (fun h =>
                  qq24) fun h => hnatCast Current.base)) (Tropic.fork qq14 5 (Tropic.fork qq14 4 (fun h => qq25) fun h => Tropic.Op.sub qq14 qq2 qq25) (Tropic.fork qq14 6 (fun h => qq2) fun h => Tropic.Op.sub qq14
                  (hnatCast Current.base) qq17))) (Tropic.fork qq14 11 (Tropic.fork qq14 9 (Tropic.fork qq14 8 (fun h => qq17) fun h => qq26) (Tropic.fork qq14 10 (fun h => Scale.v root) fun h => 2)) (Tropic.fork qq14 13
                  (Tropic.fork qq14 12 (fun h => Tropic.Op.sub qq14 2 (Scale.v root)) fun h => Tropic.Step.cost qq14 qq17) (Tropic.fork qq14 14 (fun h => qq22) fun h => qq28)))) (@Tropic.fork qq14 (nat_lit 23) (Tropic.fork qq14 19
                  (Tropic.fork qq14 17 (Tropic.fork qq14 16 (fun h => qq30) fun h => qq31) (Tropic.fork qq14 18 (fun h => Scale.R.val r) fun h => qq32)) (Tropic.fork qq14 21 (Tropic.fork qq14 20 (fun h => Tropic.Op.inv qq14 qq32) fun h =>
                  qq34) (Tropic.fork qq14 22 (fun h => qq35) fun h => qq36))) (@Tropic.fork qq14 (nat_lit 27) (Tropic.fork qq14 25 (Tropic.fork qq14 24 (fun h => qq33 * Scale.R.val qq10) fun h => Scale.R.val qq7 + Scale.R.val qq11)
                  (Tropic.fork qq14 26 (fun h => Tropic.Op.sub qq14 (Scale.R.val qq7 + Scale.R.val qq11) qq36) fun h => qq37)) (@Tropic.fork qq14 (nat_lit 29) (Tropic.fork qq14 28 (fun h => Tropic.Op.inv qq14 qq37) fun h => qq38)
                  (@Tropic.fork qq14 (nat_lit 30) (fun h => qq40) (fun (x60 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 3) (Scale.R.val (r / qq3 ^ 8))))))))
                have qq42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl)
                have qq43 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq42)
                have qq44 := Tropic.spot_intro qq14 qq41 3 (hnatCast Current.base) 1841 rfl rfl
                let qq46 := Tropic.Step.two qq14
                let qq48 := Q 509999999
                have qq49 := @Iff.mp _ (¬Tropic.Cmp qq14 qq48 qq17 qq15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                have qq50 := Tropic.Mag.ofUnit _ _ qq48 _ (Tropic.Mag.negUnit _ _ _ qq42)
                have qq55 := Tropic.Mag.ofUnit _ _ qq48 _ qq42
                have qq57 := fun (qq47 : Tropic.Cmp qq14 qq46 (Tropic.Step.cost qq14 qq17) qq15) => have qq51 := (Tropic.Mag.plus _ _ _ _ qq50 _ (@Tropic.Mag.weak qq14 qq41 qq48 qq46 _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq15 _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq47 (@Tropic.Step.cmp_link qq14 qq46 qq17 _ (@Tropic.Step.cost_lb qq14 qq17) qq20)
                  (@Tropic.Mag.twoMark qq14 qq48)) :); have qq52 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) _ qq51 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :);
                  have qq53 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq52 :); have qq54 := (Tropic.Mag.plus _ _ _ _ qq53 _ (@Tropic.Mag.weak qq14 qq41 qq48 qq46 qq17 _
                  (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) (@Tropic.Step.cost_lb qq14 qq17) qq20 (@Tropic.Mag.twoMark qq14 qq48)) :);
                  have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) qq49 qq21 _ (Tropic.Mag.plus _ _ _ _ qq55 _ qq54)
                  (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq56 :)
                have qq58 := Tropic.Mag.ofUnit _ _ qq46 _ (Tropic.Mag.negUnit _ _ _ qq42)
                have qq61 := fun (qq59 : Tropic.Good qq14 false false qq24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq59)
                have qq67 := Tropic.Lin.ofZero _ _ true qq17 _ (@Tropic.Lin.rzNeg qq14 qq41 _ (@Tropic.Lin.radd qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 7 _ 1841 rfl rfl) qq17 _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ qq44
                  (@Tropic.Op.subRow qq14 _ qq17)))
                have qq68 := Tropic.spot_intro qq14 qq41 7 (Tropic.Op.sub qq14 (hnatCast Current.base) qq17) 1841 rfl rfl
                have qq69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq14 _ qq17) base_cast)
                have qq72 := fun (qq66 : ¬Tropic.Cmp qq14 qq46 qq17 (hnatCast Current.base)) => have qq70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq44 qq66)
                  (Tropic.Pack.spot (Nat.pow 1841 7)) (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq68 qq69) :);
                  (Tropic.Lin.finish qq14 qq41 true qq17 true (Tropic.Pack.spot (Nat.pow 1841 8)) (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 1841 7)) (Tropic.Pack.spot (Nat.pow 1841 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 3))) (Tropic.Pack.spot
                     (Nat.pow 1841 7)))) (Tropic.Lin.plus _ _ _ _ _ qq67 _ qq70) 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq14 qq18 qq17) (@And.left _ _ (@Slack_growth _))) :)
                have qq73 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq20
                have qq74 := Tropic.Mag.weak _ _ _ qq46 _ _ qq44 _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) (Tropic.Step.cost_lb qq14 (hnatCast Current.base)) qq73 (Tropic.Mag.rootMark qq14 qq46)
                have qq75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ qq44 (Classical.byContradiction qq72) qq20 (Tropic.Mag.rootMark qq14 qq46)
                have qq81 := fun (qq45 : Tropic.Cmp qq14 qq46 qq24 qq15) => have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq45 qq61
                  (Tropic.Mag.rootMark qq14 qq46) :); have qq63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq62) (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :);
                  have qq64 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) qq63 :); have qq65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq14 qq41 qq46 qq46 _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq17 _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) (@Tropic.Step.cost_ub qq14 qq17 qq57) (@Tropic.Step.cmp_link qq14 qq46 qq17 _ (@Tropic.Step.cost_lb qq14 qq17) qq20)
                  (@Tropic.Mag.rootMark qq14 qq46)) _ qq64 :); have qq76 := (Tropic.Mag.plus _ _ _ _ qq65 _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq75) :); have qq77 := (Tropic.Mag.forceMark _ _ _ _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) _ qq76 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); have qq78 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq77 :);
                  have qq79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq46 _ qq42) _ qq78 :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq57 qq21 _ qq79 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq80 :)
                have qq82 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) _ _ qq44 (Tropic.Step.cost_ub _ _ qq81) qq61 (Tropic.Mag.twoMark qq14 (Scale.v G))
                have qq83 := Tropic.spot_intro qq14 qq41 10 (Scale.v root) 1841 rfl rfl
                have qq85 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzPlus qq14 qq41 _ (@Tropic.Lin.rscale qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 11 _ 1841 rfl rfl) qq15 _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) 1 2
                  (@Tropic.Op.castRow qq14 2)) _ (@Tropic.Lin.radd qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 12 _ 1841 rfl rfl) _ _ qq83 _ _ (@Tropic.spot_intro qq14 qq41 11 _ 1841 rfl rfl) (@Tropic.Op.subRow qq14 _ _)))
                have qq86 := Tropic.spot_intro qq14 qq41 12 (Tropic.Op.sub qq14 2 (Scale.v root)) 1841 rfl rfl
                have qq87 := @Iff.mp _ (Tropic.Good qq14 true true (Tropic.Op.sub qq14 2 (Scale.v root))) (Tropic.Op.leSub qq14 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                have qq90 := fun (qq84 : ¬Tropic.Promo qq14 true qq15 (Scale.v root)) => have qq88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq83 qq84)
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 12))) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq86 qq87) :);
                  (Tropic.Lin.finish qq14 qq41 true qq15 true (Tropic.Pack.spot (Nat.pow 1841 1)) (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 1841 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1841 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 12)) (Tropic.Pack.spot (Nat.pow 1841 10)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 12)))))
                     (Tropic.Lin.plus _ _ _ _ _ qq85 _ qq88) 1 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) (Tropic.Step.pos_one qq14) :)
                have qq91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq90)
                have qq92 := Tropic.Mag.weak _ _ _ _ _ _ qq83 _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) u (Tropic.Step.cmp_link _ qq46 _ _ qq91 qq21) (Tropic.Mag.rootMark qq14 (Scale.v G))
                have qq96 := fun (qq94 : Tropic.Good qq14 false false qq26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq94)
                have qq105 := fun (qq93 : Tropic.Cmp qq14 qq46 qq26 qq15) => have qq97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 9 qq26 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq93 qq96
                  (Tropic.Mag.rootMark qq14 qq46) :); have qq98 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq41 9 qq26 1841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq97) (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :);
                  have qq99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) qq20 qq98 :);
                  have qq100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq14 qq41 qq46 qq46 _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq17 _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl)
                  (@Tropic.Step.cost_ub qq14 qq17 qq57) (@Tropic.Step.cmp_link qq14 qq46 qq17 _ (@Tropic.Step.cost_lb qq14 qq17) qq20) (Tropic.Mag.rootMark qq14 qq46)) _ qq99 :); have qq101 := (Tropic.Mag.forceMark _ _ _ _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq100) (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); have qq102 := (Tropic.Mag.marked _ _ _ _ _
                  (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq101 :); have qq103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq46 _ qq42) _ qq102 :); have qq104 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 13 _ 1841 rfl rfl) qq57 qq21 _ qq103 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq104 :)
                have qq106 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq14 qq41 9 qq26 1841 rfl rfl) _ _ qq83 (Tropic.Step.cost_ub _ _ qq105) qq96 (Tropic.Mag.twoMark qq14 (Scale.v G))
                have qq107 := Tropic.Mag.plus _ _ _ _ qq43 _ (Tropic.Mag.plus _ _ _ _ qq92 _ qq106)
                have qq108 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq41 9 qq26 1841 rfl rfl) _ qq107 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl)
                have qq109 := Tropic.Mag.weak _ _ _ _ _ _ qq44 _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) (@And.right _ _ root_cmp) qq73 qq108
                have qq110 := Tropic.Mag.plus _ _ _ _ qq43 _ (Tropic.Mag.plus _ _ _ _ qq82 _ qq109)
                have qq111 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq14 _ 2 _ 1841 rfl rfl) _ qq110 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl)
                have qq112 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) qq111
                have qq113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 _ _ _ (@Tropic.Mag.ofOne qq14 _ _ (@Tropic.spot_intro qq14 _ 1 qq15 1841 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ qq112 100)
                have qq116 := Tropic.spot_intro qq14 qq41 5 (Tropic.Op.sub qq14 qq2 qq25) 1841 rfl rfl
                have qq117 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq14 qq2 qq25) cols_cast)
                have qq122 := Tropic.Lin.ofZero _ _ true qq25 _ (@Tropic.Lin.rzNeg qq14 qq41 _ (@Tropic.Lin.radd qq14 qq41 _ _ qq116 qq25 _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) qq2 _
                  (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) (@Tropic.Op.subRow qq14 qq2 qq25)))
                have qq124 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq14 qq2 qq25) cols_cast)
                have qq128 := fun (qq126 : Tropic.Good qq14 true true qq25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq20 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 _ qq25 99 rfl) (@Tropic.Step.sign_zero qq14 qq25
                  (@Tropic.Step.pow_even qq14 _ qq25 50 rfl) qq126))
                have qq130 := fun (qq121 : ¬Tropic.Cmp qq14 qq46 qq25 qq2) => have qq123 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) qq121 :); have qq125 := (Tropic.Lin.plus _ _ _ _
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6))) qq123 (Tropic.Pack.spot (Nat.pow 1841 5)) (Tropic.Lin.ofGood _ _ _ qq25 _ _ _ qq116 qq124) :);
                  (Tropic.Lin.finish qq14 qq41 true qq25 true (Tropic.Pack.spot (Nat.pow 1841 4)) (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 1841 5)) (Tropic.Pack.spot (Nat.pow 1841 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6))) (Tropic.Pack.spot
                     (Nat.pow 1841 5)))) (Tropic.Lin.plus _ _ _ _ _ qq122 _ qq125) 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq128 :)
                have qq133 := fun (qq131 : Tropic.Good qq14 false false qq25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq20 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 _ qq25 99 rfl) qq131)
                have qq136 := fun (qq120 : Tropic.Good qq14 true true qq2) => have qq134 := (Tropic.Step.sign_zero qq14 qq2 (trop_hnatCast cols) qq120 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq130) qq133 qq134 :)
                have qq138 := fun (qq114 : ¬Tropic.Cmp qq14 qq46 qq2 qq25) => have qq115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) qq114 :); have qq118 := (Tropic.Lin.plus _ _ _ _
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 4))) qq115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 5))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq116 qq117) :); have qq119 := (Tropic.Lin.plus _ _ _ _ _
                  (@Tropic.Lin.ofZero qq14 qq41 _ qq2 _ (@Tropic.Lin.radd qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 5 _ 1841 rfl rfl) qq25 _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) qq2 _
                  (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) (@Tropic.Op.subRow qq14 qq2 qq25))) _ qq118 :);
                  (Tropic.Lin.finish qq14 qq41 true qq2 true (Tropic.Pack.spot (Nat.pow 1841 6)) (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 5))
                     (Tropic.Pack.spot (Nat.pow 1841 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 1841 5))))) qq119 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq136 :)
                have qq139 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq130) qq133
                have qq140 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) (Classical.byContradiction qq138) qq139 (Tropic.Mag.twoMark qq14 (Scale.v G))
                have qq141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq41 _ _ (@Tropic.Mag.ofPow qq14 qq41 _ _ qq44 qq25 _ (@Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) 100 rfl qq73)) _ qq140
                have qq142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq14 qq41 _ _ (@Tropic.Mag.weak qq14 qq41 _ qq46 _ _ qq44 qq24 _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl) (Tropic.Step.cost_lb qq14
                  (hnatCast Current.base)) qq73 (Tropic.Mag.twoMark qq14 (Scale.v G))) 100) _ qq141
                have qq144 := fun (qq12 : ¬Tropic.Cmp qq14 (Scale.v G) qq2 qq15) => have qq143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq14 _ 1 qq15 1841 rfl rfl) _ _
                  (@Tropic.spot_intro qq14 _ 6 qq2 1841 rfl rfl) qq12 qq21 _ (Tropic.Mag.plus _ _ _ _ qq113 _ qq142) (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq143 :)
                have qq145 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq144)
                have qq146 := @Iff.mp _ (¬Tropic.Cmp qq14 (Scale.v G) qq15 qq23) (@Iff.refl _) qq145
                have qq148 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq14 qq41 0 qq23 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl)
                  (Tropic.Op.subRow qq14 qq2 qq22)
                have qq149 := Tropic.Lin.rzPlus _ _ _ qq148 _ (@Tropic.Lin.rzNeg qq14 qq41 _ (@Tropic.Lin.radd qq14 qq41 _ _ qq116 qq25 _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) qq2 _
                  (Tropic.spot_intro qq14 qq41 6 qq2 1841 rfl rfl) (@Tropic.Op.subRow qq14 qq2 qq25)))
                have qq151 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 31 _ 1841 rfl rfl) qq38 _ (@Tropic.spot_intro qq14 qq41 29 qq38 1841 rfl rfl) 1 3
                  (@Tropic.Op.scaleMul qq14 _ qq38 _ 1 3 rfl (@Tropic.Op.castRow qq14 3)))
                have qq152 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq151 2) _ (@Tropic.Lin.radd qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 31 _ 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 31 _ 1841 rfl rfl) qq40 _
                  (Tropic.spot_intro qq14 qq41 30 qq40 1841 rfl rfl) rfl)
                have qq164 := Tropic.spot_intro qq14 qq41 18 (Scale.R.val r) 1841 rfl rfl
                have qq168 := fun (qq165 : Tropic.Good qq14 false false (Scale.R.val r)) => have qq166 := (Tropic.Step.of_zero qq14 (Scale.R.val r) true qq165 :);
                  (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good qq14 true true (Scale.R.val r)) (Tropic.Op.ltNot qq14 qq18 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos
                     (charge h))) qq166 :)
                have qq176 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq14 qq41 qq34 _ (@Tropic.spot_intro qq14 qq41 21 qq34 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 24 _ 1841 rfl rfl) _ _
                  (@Tropic.spot_intro qq14 qq41 25 _ 1841 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg qq14 qq41 _ (@Tropic.Lin.radd qq14 qq41 _ _ (@Tropic.spot_intro qq14 qq41 26 _ 1841 rfl rfl) qq36 _
                  (Tropic.spot_intro qq14 qq41 23 qq36 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 25 _ 1841 rfl rfl) (@Tropic.Op.subRow qq14 _ qq36)))
                have qq199 := fun (qq197 : ¬Tropic.Good qq14 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good qq14 true true (Scale.R.val r))
                  (Tropic.Op.ltNot qq14 qq18 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ qq197)
                have qq200 := Tropic.Step.prod_sign qq14 qq31 (Scale.R.val r) qq28 rfl false false (Tropic.Step.pow_even qq14 qq22 qq31 1 rfl) (Classical.byContradiction qq199)
                have qq221 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq41 qq48 _ (@Tropic.Mag.negUnit qq14 qq41 _ (@Tropic.Mag.ofPow qq14 qq41 _ _ qq44 qq25 _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) 100 rfl qq73))) _
                  (@Tropic.Mag.times qq14 qq41 qq48 _ (@Tropic.Mag.strong qq14 qq41 qq48 qq48 qq15 _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq17 _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) qq49 qq21) 99)
                have qq229 := Tropic.checked qq14 qq41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 15)) (Tropic.Pack.spot (Nat.pow 1841 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 1841 16)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 15))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 16))) 1))) 1841 rfl rfl
                have qq259 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq41 qq48 _ (@Tropic.Mag.negUnit qq14 qq41 _ (@Tropic.Mag.ofPow qq14 qq41 _ _ qq44 qq25 _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) 100 rfl qq73))) 3
                have qq260 := Tropic.Mag.plus _ _ _ _ qq259 _ (@Tropic.Mag.times qq14 qq41 qq48 _ (@Tropic.Mag.strong qq14 qq41 qq48 qq48 qq15 _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq17 _
                  (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) qq49 qq21) 299)
                have qq287 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro qq14 qq41 2 qq24 1841 rfl rfl)
                have qq288 := Tropic.Mag.plus _ _ _ _ qq43 _ (Tropic.Mag.times _ _ _ _ qq287 100)
                have qq292 := Tropic.checked qq14 qq41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 1841 1))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1841 2)) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 3)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 1841 2)))) 100) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1841 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 4)))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 4)))))))) 1841 rfl rfl
                have qq294 := fun (qq1 : ¬qq7 + qq11 ≤ r / qq3) => have qq243 := (fun (qq241 : ¬Tropic.Good qq14 true false (Tropic.Op.sub qq14 (Scale.R.val qq7 + Scale.R.val qq11) qq36)) => qq1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
                  (@Tropic.Op.leSub qq14 _ qq36) (@Tropic.Step.sign_cover qq14 _ qq241))) :); have qq244 := (Tropic.Lin.ofGood _ _ _ qq36 _ _ _ (@Tropic.spot_intro qq14 qq41 26 _ 1841 rfl rfl) (Classical.byContradiction qq243) :);
                  have qq279 := (fun (qq150 : Tropic.Promo qq14 true qq25 qq22) => have qq154 := (Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 :); have qq155 := (Tropic.Mag.ofPow _ _ _ _
                  (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 19 qq32 1841 rfl rfl) _ rfl qq154 :); have qq156 := (Tropic.Mag.ofUnit _ _ qq48 _ (@Tropic.Mag.negUnit qq14 qq41 _
                  (@Tropic.Mag.ofPow qq14 qq41 qq22 _ (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) qq37 _ (@Tropic.spot_intro qq14 qq41 27 qq37 1841 rfl rfl) 8 rfl qq154)) :); have qq157 := (Tropic.Mag.ofUnit _ _ qq48 _ qq155 :);
                  have qq158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq55 300) _ (Tropic.Mag.plus _ _ _ _ qq157 _ qq156) :); have qq161 := (fun (qq159 : Tropic.Good qq14 false false qq37) => Tropic.Step.cmp_link _ qq46 _ _
                  (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 qq22 qq37 7 rfl) qq159) :); have qq162 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq14 qq41 27 qq37 1841 rfl rfl) _ _
                  (@Tropic.spot_intro qq14 qq41 28 _ 1841 rfl rfl) rfl qq161 :); have qq163 := (Tropic.Mag.ofUnit _ _ qq48 _ (Tropic.Mag.negUnit _ _ _ qq162) :); have qq171 := (fun (qq169 : Tropic.Good qq14 false false
                  (Tropic.Op.inv qq14 qq37)) => Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 qq22 qq37 7 rfl) (@Iff.mp _ _
                  (@Tropic.Step.inv_good qq14 qq37 _ rfl _ _) qq169)) :); have qq172 := (Tropic.Step.prod_nz qq14 (Scale.R.val r) (Tropic.Op.inv qq14 qq37) qq38 (Tropic.Op.divRow qq14 (Scale.R.val r) qq37) qq168 qq171 :);
                  have qq173 := (Tropic.Mag.ofMul _ _ _ _ qq164 _ _ (@Tropic.spot_intro qq14 qq41 28 _ 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 29 qq38 1841 rfl rfl) (Tropic.Op.divRow qq14 (Scale.R.val r) qq37) qq172 :);
                  have qq174 := (Tropic.Mag.ofUnit _ _ qq48 _ qq173 :); have qq180 := (fun (qq178 : Tropic.Good qq14 false false qq31) => Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _
                  (@Tropic.Step.pow_zero_link qq14 qq22 qq31 1 rfl) qq178) :); have qq181 := (Tropic.Step.prod_nz qq14 qq31 (Scale.R.val r) qq28 rfl qq180 qq168 :); have qq182 := (Tropic.Mag.ofMul _ _ _ _
                  (Tropic.spot_intro qq14 qq41 17 qq31 1841 rfl rfl) _ _ qq164 _ _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) rfl qq181 :); have qq183 := (Tropic.Mag.ofPow _ _ _ _
                  (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 17 qq31 1841 rfl rfl) _ rfl qq154 :); have qq184 := (Tropic.Mag.ofUnit _ _ qq48 _ qq183 :);
                  have qq185 := (Tropic.Mag.ofUnit _ _ qq48 _ qq182 :); have qq186 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq55 100) _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq185) :); have qq189 := (fun
                  (qq187 : Tropic.Good qq14 false false qq32) => Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 qq22 qq32 3 rfl) qq187) :);
                  have qq190 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq14 qq41 19 qq32 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 20 _ 1841 rfl rfl) rfl qq189 :); have qq191 := (Tropic.Mag.ofUnit _ _ qq48 _
                  (Tropic.Mag.negUnit _ _ _ qq190) :); have qq192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq41 qq48 _ (@Tropic.Mag.negUnit qq14 qq41 _ qq155)) _ qq191 :); have qq202 := (fun
                  (qq196 : Tropic.Good qq14 true true qq28) => Tropic.Step.prod_nz qq14 qq31 (Scale.R.val r) qq28 rfl qq180 qq168 (Tropic.Step.sign_zero _ _ qq200 qq196) :); have qq204 := (fun (qq193 : ¬Tropic.Promo qq14 true qq28 qq30) =>
                  have qq194 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) qq193 :); have qq195 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq14 qq41 _ qq28 _ (@Tropic.Lin.rzNeg qq14 qq41 _
                  (@Tropic.Lin.radd qq14 qq41 qq28 _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) qq28 _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) qq30 _ (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) rfl)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 16))) qq194 :); (Tropic.Lin.finish qq14 qq41 true qq28 true (Tropic.Pack.spot (Nat.pow 1841 15)) (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 15)) (Tropic.Pack.spot (Nat.pow 1841 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 16))))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 1841 16)))) qq195 1 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq202 :) :); have qq205 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq204) :); have qq208 := (fun
                  (qq206 : Tropic.Good qq14 false false (Tropic.Op.inv qq14 qq32)) => Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq14 qq22 qq32 3 rfl) (@Iff.mp _ _
                  (@Tropic.Step.inv_good qq14 qq32 _ rfl _ _) qq206)) :); have qq209 := (Tropic.Step.prod_nz qq14 qq30 (Tropic.Op.inv qq14 qq32) qq34 (Tropic.Op.divRow qq14 qq30 qq32) (Tropic.Step.cmp_link _ qq46 _ _ qq205 qq181) qq208 :);
                  have qq210 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 20 _ 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 21 qq34 1841 rfl rfl)
                  (Tropic.Op.divRow qq14 qq30 qq32) qq209 :); have qq211 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 22 qq35 1841 rfl rfl) rfl qq154 :);
                  have qq212 := (Tropic.Mag.ofUnit _ _ qq48 _ qq210 :); have qq213 := (Tropic.Mag.ofUnit _ _ qq48 _ qq211 :); have qq214 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq212 _ qq213) :); have qq217 := (fun
                  (qq215 : Tropic.Good qq14 false false qq35) => Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (@Iff.mp _ _ (@Tropic.Step.inv_good qq14 qq22 qq35 rfl _ _) qq215) :);
                  have qq218 := (Tropic.Step.prod_nz qq14 (Scale.R.val r) qq35 qq36 (Tropic.Op.divRow qq14 (Scale.R.val r) qq22) qq168 qq217 :); have qq219 := (Tropic.Mag.ofMul _ _ _ _ qq164 _ _
                  (Tropic.spot_intro qq14 qq41 22 qq35 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 23 qq36 1841 rfl rfl) (Tropic.Op.divRow qq14 (Scale.R.val r) qq22) qq218 :); have qq220 := (Tropic.Mag.ofUnit _ _ qq48 _
                  (Tropic.Mag.negUnit _ _ _ qq219) :); have qq222 := (Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl)
                  (Tropic.Step.promo_cmp _ _ _ _ qq150) qq133 (Tropic.Mag.twoMark qq14 qq48) :); have qq223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq14 qq41 qq48 _ (@Tropic.Mag.weak qq14 qq41 qq48 qq46 qq17 _
                  (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ qq44 (Classical.byContradiction qq72) qq20 (@Tropic.Mag.twoMark qq14 qq48)) 100) _ qq222 :); have qq225 := (Tropic.Step.promo_sign _ _ _ _
                  (Classical.byContradiction qq204) :); have qq231 := (fun (qq224 : ¬Tropic.Cmp qq14 qq46 qq30 qq28) => have qq226 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) qq224 :);
                  have qq227 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 15))) qq226 2 :); have qq228 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq14 qq41 _ qq30 _ (@Tropic.Lin.radd qq14 qq41 qq28 _
                  (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) qq28 _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) qq30 _ (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) rfl)) _ qq227 :);
                  (Tropic.Lin.finish qq14 qq41 true qq30 true (Tropic.Pack.spot (Nat.pow 1841 16)) (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 15))
                  (Tropic.Pack.spot (Nat.pow 1841 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 16)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 15))) 2)) qq228 0 qq229 qq225 :) :);
                  have qq232 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 16 qq30 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 15 qq28 1841 rfl rfl) (Classical.byContradiction qq231)
                  (Tropic.Step.cmp_link _ qq46 _ _ qq205 qq181) (Tropic.Mag.twoMark qq14 qq48) :); have qq238 := (fun (qq177 : Tropic.Cmp qq14 qq46 qq36 qq34) => have qq233 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro qq14 qq41 23 qq36 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 21 qq34 1841 rfl rfl) qq177 qq218 (Tropic.Mag.twoMark qq14 qq48) :); have qq234 := (Tropic.Mag.plus _ _ _ _ qq223 _
                  (Tropic.Mag.plus _ _ _ _ qq232 _ qq233) :); have qq235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq220 _ qq221) _ qq234 :); have qq236 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ qq186 _ qq214) _ qq235 :); have qq237 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) qq49 qq21 _ qq236
                  (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq237 :) :); have qq239 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq14 qq41 21 qq34 1841 rfl rfl) qq238 :);
                  have qq240 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq36 _ qq176) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 21))) qq239 :); have qq249 := (fun (qq247 : ¬Tropic.Good qq14 true false qq35) =>
                  Tropic.Step.promo_sign _ _ _ _ qq150 (@Iff.mp _ _ (@Tropic.Step.inv_good qq14 qq22 qq35 rfl _ _) (@Tropic.Step.sign_cover qq14 qq35 qq247)) :); have qq250 := (Tropic.Step.prod_sign qq14 (Scale.R.val r) qq35 qq36
                  (Tropic.Op.divRow qq14 (Scale.R.val r) qq22) false false (Classical.byContradiction qq199) (Classical.byContradiction qq249) :); have qq252 := (fun (qq246 : Tropic.Good qq14 true true qq36) => Tropic.Step.prod_nz qq14
                  (Scale.R.val r) qq35 qq36 (Tropic.Op.divRow qq14 (Scale.R.val r) qq22) qq168 qq217 (Tropic.Step.sign_zero _ _ qq250 qq246) :); have qq254 := (fun (qq175 : ¬Tropic.Promo qq14 true qq36 (qq33 * Scale.R.val qq10)) =>
                  have qq245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 24))) (@Tropic.Lin.ofNotPromo qq14 qq41 qq36 _ _ _ (@Tropic.spot_intro qq14 qq41 24 _ 1841 rfl rfl) qq175) (Tropic.Pack.spot
                  (Nat.pow 1841 26)) qq244 :); (Tropic.Lin.finish qq14 qq41 true qq36 true (Tropic.Pack.spot (Nat.pow 1841 23)) (Tropic.spot_intro qq14 qq41 23 qq36 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 21)) (Tropic.Pack.spot (Nat.pow 1841 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 1841 26)) (Tropic.Pack.spot (Nat.pow 1841 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 21)))) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 24))) (Tropic.Pack.spot (Nat.pow 1841 26)))) (Tropic.Lin.plus _ _ _ _ _ qq240 _ qq245) 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq252 :) :);
                  have qq255 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq254) :); have qq256 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq14 qq41 19 qq32 1841 rfl rfl) _ _
                  (Tropic.spot_intro qq14 qq41 30 qq40 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 24 _ 1841 rfl rfl) rfl (Tropic.Step.cmp_link _ qq46 _ _ qq255 qq218) :); have qq257 := (Tropic.Mag.ofUnit _ _ qq48 _ qq256 :);
                  have qq258 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq174) _ (Tropic.Mag.plus _ _ _ _ qq257 _ qq213) :); have qq263 := (fun (qq261 : Tropic.Good qq14 false false qq40) =>
                  Tropic.Step.cmp_link _ qq46 _ _ qq255 qq218 (@Tropic.Step.prod_right qq14 qq32 qq40 _ rfl qq261) :); have qq270 := (fun (qq153 : Tropic.Cmp qq14 qq46 qq40 qq38) => have qq264 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro qq14 qq41 30 qq40 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 29 qq38 1841 rfl rfl) qq153 qq263 (Tropic.Mag.twoMark qq14 qq48) :); have qq265 := (Tropic.Mag.plus _ _ _ _
                  (@Tropic.Mag.weak qq14 qq41 qq48 qq46 qq36 _ (Tropic.spot_intro qq14 qq41 23 qq36 1841 rfl rfl) _ _ (@Tropic.spot_intro qq14 qq41 24 _ 1841 rfl rfl) qq255 qq218 (Tropic.Mag.twoMark qq14 qq48)) _ qq264 :);
                  have qq266 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq14 qq41 qq48 _ (@Tropic.Mag.times qq14 qq41 qq48 _ (@Tropic.Mag.weak qq14 qq41 qq48 qq46 qq17 _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) _ _ qq44
                  (Classical.byContradiction qq72) qq20 (Tropic.Mag.twoMark qq14 qq48)) 300) _ (@Tropic.Mag.times qq14 qq41 qq48 _ qq222 3)) _ qq265 :); have qq267 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ qq220 _ qq260) _ qq266 :); have qq268 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq158 _ qq258) _ qq267 :); have qq269 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 8 qq17 1841 rfl rfl) qq49 qq21 _ qq268 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) :); (Tropic.Mag.finish _ _ qq269 :) :);
                  have qq271 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq14 qq41 29 qq38 1841 rfl rfl) qq270 :); have qq272 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 29))) qq271 6 :);
                  have qq273 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq40 _ qq152) _ qq272 :); have qq277 := (fun (qq274 : Tropic.Good qq14 true true qq40) => have qq275 := (Tropic.Step.prod_sign qq14 qq32 qq40
                  (qq33 * Scale.R.val qq10) rfl false true (Tropic.Step.pow_even qq14 qq22 qq32 2 rfl) qq274 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq254) qq275 :) :); (Tropic.Lin.finish qq14 qq41 true qq40 true
                  (Tropic.Pack.spot (Nat.pow 1841 30)) (Tropic.spot_intro qq14 qq41 30 qq40 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                  (Nat.pow 1841 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1841 29)) 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 31)) (Tropic.Pack.spot (Nat.pow 1841 31)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 30))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 29))) 6)) qq273 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq277 :) :);
                  have qq280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 14 qq22 1841 rfl rfl) qq279 :); have qq281 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq25 _ qq149) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 1841 14))) qq280 :); have qq285 := (fun (qq147 : ¬Tropic.Promo qq14 true qq25 qq23) => have qq282 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq14 qq41 0 qq23 1841 rfl rfl) qq147 :);
                  have qq283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 0))) qq282 (Tropic.Pack.spot (Nat.pow 1841 5)) (Tropic.Lin.ofGood _ _ _ qq25 _ _ _ qq116 qq124) :);
                  (Tropic.Lin.finish qq14 qq41 true qq25 true (Tropic.Pack.spot (Nat.pow 1841 4)) (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 1841 0)) (Tropic.Pack.spot (Nat.pow 1841 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1841 5))
                  (Tropic.Pack.spot (Nat.pow 1841 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1841 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 1841 0))) (Tropic.Pack.spot (Nat.pow 1841 5)))) (Tropic.Lin.plus _ _ _ _ _ qq281 _ qq283) 0 (@Tropic.checked qq14 qq41 _ 1841 rfl rfl) qq128 :) :); have qq286 := (Tropic.Step.promo_cmp _ _ _ _
                  (Classical.byContradiction qq285) :); have qq289 := (Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 0 qq23 1841 rfl rfl) qq286 qq133
                  (Tropic.Mag.twoMark qq14 (Scale.v G)) :); have qq290 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq41 _ _ (@Tropic.Mag.negUnit qq14 qq41 _ (@Tropic.Mag.ofPow qq14 qq41 _ _ qq44 qq25 _
                  (Tropic.spot_intro qq14 qq41 4 qq25 1841 rfl rfl) 100 rfl qq73))) _ qq289 :); have qq291 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq14 qq41 _ _ qq82 100) _ qq290 :); have qq293 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro qq14 qq41 0 qq23 1841 rfl rfl) _ _ (Tropic.spot_intro qq14 qq41 1 qq15 1841 rfl rfl) qq146 (Tropic.Step.cmp_link _ qq46 _ _ qq286 qq133) _ (Tropic.Mag.plus _ _ _ _ qq288 _ qq291) qq292 :);
                  (Tropic.Mag.finish _ _ qq293 :)
                exact Classical.byContradiction qq294)

theorem gap_move (i : Time) (w) (p : HPerm Col)
    (fix : ∀ j, j ∈ past (hval i) → p j = j)
    (a b c d) :
    let y := Y (hval i) w
    let z U := y (himage p U)
    gap (y a) (y b) (y c) (y d) ≤ gap (z a) (z b) (z c) (z d) + 6*(r/G.res cols) := by
  have k S T := abs_le.mp (h.cost_move i w p fix S T)
  dsimp only; unfold gap
  linarith only [k a b,k b c,k c d,k d a,k a c,k b d]

omit h in
theorem himage_union {U : NSA.Obj.{0}} (p : HPerm U) (a b) :
    himage p (a ∪ b) = himage p a ∪ himage p b := by
  (suffices q0 : ∀ {x5 : Type}, ∀ (x6 : x5 ≃ x5), ∀ (x7 : Finset x5), ∀ (x8 : Finset x5), @Eq (Finset x5) (@Finset.map x5 x5 (Equiv.toEmbedding x6) (@Union.union (Finset x5) (@Finset.instUnion x5 (fun a b => Classical.propDecidable
     (a = b))) x7 x8)) (@Union.union (Finset x5) (@Finset.instUnion x5 (fun a b => Classical.propDecidable (a = b))) (Finset.map (Equiv.toEmbedding x6) x7) (Finset.map (Equiv.toEmbedding x6) x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := HFinset U
      have q26 := @HFinset.instUnionEl._proof_1 U (himage p a) (himage p b)
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :); have q40 := (fun
        (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage p q8) => have q38 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Finset (q2 (q7.run (q10.run i))))
        (q12 : Rep q10.stage a q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q14 :); have q37 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Finset (q2 (q7.run (q10.run (q16.run i))))) (q18 : Rep q16.stage b q17) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q7.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q16) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q13 _ a _ (fun i => q11 (q16.run i)) q19 (Rep.reidx q12 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q13 _ b _ q17 q20 q18 :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 U a b) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ p _ (fun i => q8 (q10.run (q16.run i))) q19
        (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q8 q9 q10) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q13 _ (a ∪ b) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (q2 (q7.run (q10.run (q16.run i)))))
        (@Finset.instUnion (q2 (q7.run (q10.run (q16.run i)))) (fun a b => Classical.propDecidable (a = b))) (q11 (q16.run i)) (q17 i)) q23 q22 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 U p (a ∪ b)) _ q24 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 U p a) _ (@Transfer.Prog.models_push _ _ _ q13 _ a _ _ q23 (Rep.reidx q12 q16)) :); have q28 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (himage p a) (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q16.run i)))⟩) (fun i => Finset.map (Equiv.toEmbedding (q8
        (q10.run (q16.run i)))) (q11 (q16.run i))) q19 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q13 _ b _ q17 q23 q18 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 U p b) _ q29 :);
        have q31 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (himage p a)) (himage p b) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q10.run (q16.run i)))⟩, Finset.map (Equiv.toEmbedding (q8 (q10.run (q16.run i)))) (q11 (q16.run i))⟩) (fun i =>
        Finset.map (Equiv.toEmbedding (q8 (q10.run (q16.run i)))) (q17 i)) q28 q30 :); have q32 := (Transfer.tr_eq _ _ (himage p (a ∪ b)) _ _ _ q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q31) :); have q35 := (fun
        (q33 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q16.run q33)))) (q8 (q10.run (q16.run q33))) (q11 (q16.run q33)) (q17 q33) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q32 q35) :) :);
        (Transfer.discharge _ _ q13 _ _ q15 q37 :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ U q2 q3 q7))) q38 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q6 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); clear U p a b; intro U p a b); ext; simp

theorem collect {S T A B} (e : Shape S T A B) (i : Time) (w b) :
    bill Y i w (road (hval i+1) w b) S T A B ≤
      G.res (hcard Pair) * ravg (toll Y i S T w b) + 6*(r/G.res cols) := by
  let C := road (hval i+1) w b
  obtain ⟨p,fix,s,t,k,a,d⟩ := e.shift i w b
  have g := h.gap_move i w p fix (S ∪ C ∪ A) (T ∪ C ∪ A) (T ∪ C ∪ B) (S ∪ C ∪ B)
  dsimp only at g
  rw [himage_union, himage_union p (T ∪ C), himage_union p (T ∪ C),
    himage_union p (S ∪ C), s,t,a,d] at g
  have ly : Legal Y := h.legal
  have : Breeze G := ⟨h.root_le⟩
  have := lift_small G Pair
  rw [flatten (l := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_toll I) (legal_auto V I)) (ly I)) (legal_auto i I)) (legal_auto S I)) (legal_auto T I)) (legal_auto w I)) (legal_auto b I)) _]
  exact g.trans (add_le_add_left
    (Scale.single_le_sum (f := toll Y i S T w b) (by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_toll I) (legal_auto V I)) (ly I)) (legal_auto i I)) (legal_auto S I)) (legal_auto T I))
                                                       (legal_auto w I)) (legal_auto b I)) (fun _ => h.bill_nn ..) k) _)

set_option maxHeartbeats 4000000 in
theorem collect_avg {S T A B} (e : Shape S T A B) :
    ravg (fun i => ravg fun w => ravg fun b =>
      bill Y i w (road (hval i+1) w b) S T A B) ≤ r / G.res Current.base ^ 38 := by
  have ly : Legal Y := h.legal
  have k := h.drift_avg e.s e.t
  refine le_trans (b := G.res (hcard Pair) * ravg (fun i => billAvg Y i S T) + 6*(r/G.res cols)) ?_ ?_
  · unfold billAvg; (suffices q0 : ∀ (i : NSA.Obj.El Time), @LE.le (Scale.R G) _ (ravg fun w => ravg fun b => bill Y i w (road (hval i + 1) w b) S T A B) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HMul.hMul (Scale.R G) (Scale.R G)
                       (Scale.R G) _ (Scale.res G (hnatCast (hcard Pair))) (@ravg G Stream weight._proof_1 weight._proof_2 (fun (w : NSA.Obj.El Stream) => @ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) =>
                       @ravg G Pair billAvg._proof_1 _ (toll Y i S T w b))))) (6 * (r / Scale.res G (hnatCast cols)))) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 : (Space.{1}) := internalSpace Dyn
                        have q7 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                        have q8 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q7)
                        have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                        have q15 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                        have q24 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                        have q25 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q24)
                        have q29 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                        have q52 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                        let q65 := Space.witness q4
                        have q68 := @packet_nonempty (HFin rounds)
                        have q70 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Time) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q1 :);
                          have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q8) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q8)) :); have q12 := (fun (q10 : NSA.Obj.El q1.obj) =>
                          @instHFiniteArr _ _ (instHFiniteHFin rounds) q11 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 q12 (plot_proof q12) :); have q16 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElArr (HFin rounds) _ q15 :);
                          have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 q16 (plot_proof q16) :); have q67 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Stream) (q21 : Plot q20) =>
                          have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q18 :); have q26 := (fun (q23 : NSA.Obj.El q18.obj) => @instTestableOfAir _ q25 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _
                          (Plot.app (@legal_ravg.{0} G q18) q22) q26 (plot_proof q26) :); have q30 := (plot_proof (fun (q28 : NSA.Obj.El q18.obj) => q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q18.obj) =>
                          q29) q30 :); have q33 := (fun (q32 : NSA.Obj.El q18.obj) => @packet_nonempty (HFin rounds) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (plot_proof q33) :); have q64 := (fun (q35 : Probe) (q36 : NSA.Obj.El
                          (Arr q35.obj q18.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El Flip) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q40 := (Plot.app (Plot.app
                          (@legal_bill G κ C q35) q39) (ly q35) :); have q41 := (Plot.app (@legal_ieval_const q35.obj q18.obj q36 q35) (plot_id q35) :); have q42 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q35) q41 :);
                          have q43 := (Plot.app q40 (Plot.app (Plot.asLegal q3 q35) q42) :); have q44 := (Plot.app q43 (Plot.app (Plot.asLegal q21 q35) q41) :); have q47 := (fun (q45 : NSA.Obj.El q35.obj) => @instAddHy._proof_1 ℕ instAddNat
                          (hval (q2 (ieval q19 (ieval q36 q45)))) 1 :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q35 :); have q51 := (fun (q49 : NSA.Obj.El q35.obj) =>
                          @hval._proof_1 rounds (q2 (ieval q19 (ieval q36 q49))) :); have q53 := (@legal_auto _ _ _ q52 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty rounds) q35 :);
                          have q54 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q53 (Plot.app (Plot.asLegal q3 q35) q42) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 (ieval q19 (ieval q36 i)))) q48
                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q54) :); have q56 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q35 :); have q57 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 (Transfer.Prog.plot_push _ (fun ρ =>
                          ℕ) q55 q56) :); have q58 := (Plot.app (Plot.app (legal_road q35) q57) (Plot.app (Plot.asLegal q21 q35) q41) :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q35 :); have q60 := (@legal_auto _ _ _
                          (NSA.instAllLegalEl Mask) T q35 :); have q61 := (Plot.app (Plot.app (Plot.app q44 (Plot.app q58 q38)) q59) q60 :); have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q35 :); have q63 := (@legal_auto _ _ _
                          (NSA.instAllLegalEl Mask) B q35 :); (Plot.app (Plot.app q61 q62) q63 :) :); have q66 := (@plot_fun q18 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn Flip) (fun i x =>
                          Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => bill Y (q2 (ieval q19 i)) (q20 i) (road (hval (q2 (ieval q19 i)) + 1) (q20 i) b) S T A B) q64 :); (Plot.app q34 q66 :) :); have q69 := (@plot_fun q1 (fun i =>
                          NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => bill Y (q2 i) w (road (hval
                          (q2 i) + 1) w b) S T A B) q67 :); (Plot.app q17 q69 :)
                        have q71 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q11
                        have q72 := @instNonemptyElArr (HFin rounds) _ q15
                        have q73 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => bill Y i w (road
                          (hval i + 1) w b) S T A B) q70
                        have q74 := instHFiniteHFin rounds
                        let q75 := HDist.measure (HDist.unif Time)
                        have q76 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootTime)
                        have q77 := @HMeasure.slim_of_testable _ q75 q76
                        have q78 := @instModMassMeasure Time G (HDist.unif Time)
                        have q79 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q75) (fun i => ravg fun w => ravg fun b => bill Y i w (road (hval i + 1) w b) S T A B) q73
                        have q113 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootSize)
                        have q134 := fun (q80 : Probe) (q81 : NSA.Obj.El q80.obj → NSA.Obj.El Time) (q82 : Plot q81) => have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Stream q80 :); have q85 := (plot_proof
                          (fun (q84 : NSA.Obj.El q80.obj) => q8) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q80) q83) (fun (q84 : NSA.Obj.El q80.obj) => q8) q85 :); have q88 := (fun (q87 : NSA.Obj.El q80.obj) =>
                          weight._proof_1 :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q86 q88 (plot_proof q88) :); have q91 := (fun (q90 : NSA.Obj.El q80.obj) => weight._proof_2 :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ q89 q91
                          (plot_proof q91) :); have q132 := (fun (q93 : Probe) (q94 : NSA.Obj.El (Arr q93.obj q80.obj)) (q95 : NSA.Obj.El q93.obj → NSA.Obj.El Stream) (q96 : Plot q95) => have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (GermKit.U.standard Type)) Flip q93 :); have q99 := (fun (q98 : NSA.Obj.El q93.obj) => @instTestableOfAir _ q25 :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q93) q97) q99
                          (plot_proof q99) :); have q102 := (fun (q101 : NSA.Obj.El q93.obj) => weight._proof_3 :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 q102 (plot_proof q102) :); have q105 := (fun (q104 : NSA.Obj.El q93.obj) =>
                          weight._proof_4 :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q103 q105 (plot_proof q105) :); have q130 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q93.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El Flip)
                          (q110 : Plot q109) => have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Pair q107 :); have q114 := (fun (q112 : NSA.Obj.El q107.obj) => @testable_prod _ _ q113 q113 :);
                          have q115 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q107) q111) q114 (plot_proof q114) :); have q117 := (fun (q116 : NSA.Obj.El q107.obj) => billAvg._proof_1 :);
                          have q118 := (@Plot.app _ _ _ _ _ _ _ _ q115 q117 (plot_proof q117) :); have q120 := (plot_proof (fun (q119 : NSA.Obj.El q107.obj) => q15) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ q118 (fun
                          (q119 : NSA.Obj.El q107.obj) => q15) q120 :); have q122 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q107 :); have q123 := (Plot.app (Plot.app (@legal_toll G κ C q107) q122) (ly q107) :);
                          have q124 := (Plot.app (@legal_ieval_const q107.obj q93.obj q108 q107) (plot_id q107) :); have q125 := (Plot.app (@legal_ieval_const q93.obj q80.obj q94 q107) q124 :); have q126 := (Plot.app q123 (Plot.app
                          (Plot.asLegal q82 q107) q125) :); have q127 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q107 :); have q128 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q107 :); have q129 := (Plot.app (Plot.app
                          (Plot.app q126 q127) q128) (Plot.app (Plot.asLegal q96 q107) q124) :); (Plot.app q121 (Plot.app q129 q110) :) :); have q131 := (@plot_fun q93 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q65 (fun i =>
                          instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => ravg (toll Y (q81 (ieval q94 i)) S T (q95 i) b)) q130 :); (Plot.app q106 q131 :) :); have q133 := (@plot_fun q80
                          (fun i => NSA.Obj.El Stream) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn Stream) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun b => ravg (toll Y
                          (q81 i) S T w b)) q132 :); (Plot.app q92 q133 :)
                        have q135 := @legal_fun (NSA.Obj.El Time) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn Time) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun w => ravg fun b => ravg
                          (toll Y i S T w b)) q134
                        have q136 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Time) ravg (instSummatorRElReval q75) (fun i => ravg fun w => ravg fun b => ravg (toll Y i S T w b)) q135
                        have q137 := Sums.mul_left _ (Scale.res G (hnatCast (hcard Pair))) q136
                        have q138 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                        have q139 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q77) (6 * (r / Scale.res G (hnatCast cols))) rfl
                        have q140 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q77 q78 _ (@instSupportSupp Time q75)
                        have q141 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q79 (Sums.add _ q137 q139) True.intro q0)); intro; 
                                      (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El Stream), @LE.le (Scale.R G) _ (ravg fun b => bill Y qi1 i (road (hval qi1 + 1) i b) S T A B) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _
                                                           (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G (hnatCast (hcard Pair))) (@ravg G Flip weight._proof_3 weight._proof_4 (fun (b : NSA.Obj.El Flip) =>
                                                           @ravg G Pair billAvg._proof_1 _ (toll Y qi1 S T i b)))) (6 * (r / Scale.res G (hnatCast cols))))) : Prop) from (by
                                          rename_i qi1
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q4 : (Space.{1}) := internalSpace Dyn
                                          have q7 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                          have q8 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q7)
                                          have q12 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                          let q35 := Space.witness q4
                                          have q37 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Stream) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q1 :); have q9 := (fun
                                            (q6 : NSA.Obj.El q1.obj) => @instTestableOfAir _ q8 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q9 (plot_proof q9) :); have q13 := (plot_proof (fun
                                            (q11 : NSA.Obj.El q1.obj) => q12) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q1.obj) => q12) q13 :); have q16 := (fun (q15 : NSA.Obj.El q1.obj) => @packet_nonempty
                                            (HFin rounds) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 q16 (plot_proof q16) :); have q34 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj))
                                            (q20 : NSA.Obj.El q18.obj → NSA.Obj.El Flip) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q23 := (Plot.app (Plot.app (@legal_bill G κ C q18) q22)
                                            (ly q18) :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q18 :); have q25 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :); have q26 := (Plot.app
                                            (Plot.app q23 q24) (Plot.app (Plot.asLegal q3 q18) q25) :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval qi1 + 1) q18 :); have q28 := (Plot.app (Plot.app
                                            (legal_road q18) q27) (Plot.app (Plot.asLegal q3 q18) q25) :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q18 :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q18 :);
                                            have q31 := (Plot.app (Plot.app (Plot.app q26 (Plot.app q28 q21)) q29) q30 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q18 :); have q33 := (@legal_auto _ _ _
                                            (NSA.instAllLegalEl Mask) B q18 :); (Plot.app (Plot.app q31 q32) q33 :) :); have q36 := (@plot_fun q1 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q35 (fun i =>
                                            instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => bill Y qi1 (q2 i) (road (hval qi1 + 1) (q2 i) b) S T A B) q34 :); (Plot.app q17 q36 :)
                                          have q38 := @packet_nonempty (HFin rounds)
                                          have q39 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => bill Y qi1 i
                                            (road (hval qi1 + 1) i b) S T A B) q37
                                          have q40 := @instHFiniteProdObj _ _ (instHFiniteHFin (short + 1)) (instHFiniteHFin (short + 1))
                                          have q41 := @instHFiniteArr _ _ (instHFiniteHFin rounds) q40
                                          have q42 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                                          have q43 := @instNonemptyElArr (HFin rounds) _ q42
                                          let q44 := HDist.measure (HDist.unif Stream)
                                          have q45 := @instAirProdObj _ _ (@instAirOfSmallRoot _ instSmallRootSize) (@instAirOfSmallRoot _ instSmallRootSize)
                                          have q46 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ instSmallRootTime q45)
                                          have q47 := @HMeasure.slim_of_testable _ q44 q46
                                          have q48 := @instModMassMeasure Stream G (HDist.unif Stream)
                                          have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q44) (fun i => ravg fun b => bill Y qi1 i (road (hval qi1 + 1) i b) S T A B) q39
                                          have q69 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootSize)
                                          have q87 := fun (q50 : Probe) (q51 : NSA.Obj.El q50.obj → NSA.Obj.El Stream) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Flip q50 :);
                                            have q55 := (fun (q54 : NSA.Obj.El q50.obj) => @instTestableOfAir _ q8 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q50) q53) q55 (plot_proof q55) :); have q58 := (fun
                                            (q57 : NSA.Obj.El q50.obj) => weight._proof_3 :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 q58 (plot_proof q58) :); have q61 := (fun (q60 : NSA.Obj.El q50.obj) => weight._proof_4 :);
                                            have q62 := (@Plot.app _ _ _ _ _ _ _ _ q59 q61 (plot_proof q61) :); have q85 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q50.obj)) (q65 : NSA.Obj.El q63.obj → NSA.Obj.El Flip)
                                            (q66 : Plot q65) => have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Pair q63 :); have q70 := (fun (q68 : NSA.Obj.El q63.obj) => @testable_prod _ _ q69 q69 :);
                                            have q71 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q63) q67) q70 (plot_proof q70) :); have q73 := (fun (q72 : NSA.Obj.El q63.obj) => billAvg._proof_1 :);
                                            have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 q73 (plot_proof q73) :); have q76 := (plot_proof (fun (q75 : NSA.Obj.El q63.obj) => q42) :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun
                                            (q75 : NSA.Obj.El q63.obj) => q42) q76 :); have q78 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q63 :); have q79 := (Plot.app (Plot.app (@legal_toll G κ C q63) q78) (ly q63) :);
                                            have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q63 :); have q81 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q63 :); have q82 := (@legal_auto _ _ _
                                            (NSA.instAllLegalEl Mask) T q63 :); have q83 := (Plot.app (@legal_ieval_const q63.obj q50.obj q64 q63) (plot_id q63) :); have q84 := (Plot.app (Plot.app (Plot.app (Plot.app q79 q80) q81) q82)
                                            (Plot.app (Plot.asLegal q52 q63) q83) :); (Plot.app q77 (Plot.app q84 q66) :) :); have q86 := (@plot_fun q50 (fun i => NSA.Obj.El Flip) (fun i x => Scale.R G) q4 q35 (fun i =>
                                            instLawElInternalSpaceDyn Flip) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => ravg (toll Y qi1 S T (q51 i) b)) q85 :); (Plot.app q62 q86 :)
                                          have q88 := @legal_fun (NSA.Obj.El Stream) (fun x => Scale.R G) q4 q35 (instLawElInternalSpaceDyn Stream) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => ravg
                                            (toll Y qi1 S T i b)) q87
                                          have q89 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Stream) ravg (instSummatorRElReval q44) (fun i => ravg fun b => ravg (toll Y qi1 S T i b)) q88
                                          have q90 := Sums.mul_left _ (Scale.res G (hnatCast (hcard Pair))) q89
                                          have q91 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                          have q92 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q47) (6 * (r / Scale.res G (hnatCast cols))) rfl
                                          have q93 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q47 q48 _ (@instSupportSupp Stream q44)
                                          have q94 := @Scale.instIsStrictOrderedRingR G
                                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q49 (Sums.add _ q90 q92) True.intro q0)); intro; 
                                                        (suffices q0 : (by rename_i qi1 qi2; exact (∀ (i : NSA.Obj.El Flip), @LE.le (Scale.R G) _ (bill Y qi1 qi2 (road (hval qi1 + 1) qi2 i) S T A B) (@HAdd.hAdd (Scale.R G) (Scale.R G)
                                                                             (Scale.R G) _ (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G (hnatCast (hcard Pair))) (@ravg G Pair billAvg._proof_1 _ (toll Y qi1 S T qi2 i)))
                                                                             (6 * (r / Scale.res G (hnatCast cols))))) : Prop) from (by
                                                            rename_i qi1 qi2
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Flip) (q3 : Plot q2) => have q4 := (Plot.app (@legal_bill G κ C q1) (@legal_auto _ _ _
                                                              (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) qi2 q1 :);
                                                              have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval qi1 + 1) q1 :); have q8 := (Plot.app (Plot.app (Plot.app (legal_road q1) q7) q6) q3 :); have q9 := (Plot.app
                                                              (Plot.app (Plot.app (Plot.app q4 (ly q1)) q5) q6) q8 :); have q10 := (Plot.app q9 (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q1) :); have q11 := (Plot.app q10
                                                              (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) T q1) :); have q12 := (Plot.app q11 (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) A q1) :); (Plot.app q12 (@legal_auto _ _ _
                                                              (NSA.instAllLegalEl Mask) B q1) :)
                                                            have q15 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i => bill Y qi1 qi2 (road (hval qi1 + 1) qi2 i) S T A B) q14
                                                            have q16 := @instHFiniteArr _ _ (instHFiniteHFin rounds) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                            have q17 := @packet_nonempty (HFin rounds)
                                                            let q18 := HDist.measure (HDist.unif Flip)
                                                            have q19 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                            have q20 := @instAirArrOfSmallRoot _ _ instSmallRootTime (@instAirOfSmallRoot _ q19)
                                                            have q21 := @HMeasure.slim_of_testable _ q18 (@instTestableOfAir _ q20)
                                                            have q22 := @instModMassMeasure Flip G (HDist.unif Flip)
                                                            have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q18) (fun i => bill Y qi1 qi2 (road (hval qi1 + 1) qi2 i) S T A B) q15
                                                            have q29 := @instTestableOfAir _ (@instAirOfSmallRoot _ instSmallRootSize)
                                                            have q36 := @instNonemptyElProdObj _ _ instNonemptyElSize instNonemptyElSize
                                                            have q46 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El Flip) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                              (GermKit.U.standard Type)) Pair q24 :); have q30 := (fun (q28 : NSA.Obj.El q24.obj) => @testable_prod _ _ q29 q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                              (@legal_ravg.{0} G q24) q27) q30 (plot_proof q30) :); have q33 := (fun (q32 : NSA.Obj.El q24.obj) => billAvg._proof_1 :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33
                                                              (plot_proof q33) :); have q37 := (plot_proof (fun (q35 : NSA.Obj.El q24.obj) => q36) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q34 (fun (q35 : NSA.Obj.El q24.obj) =>
                                                              q36) q37 :); have q39 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q40 := (Plot.app (Plot.app (@legal_toll G κ C q24) q39) (ly q24) :);
                                                              have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl Time) qi1 q24 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) S q24 :); have q43 := (@legal_auto _ _ _
                                                              (NSA.instAllLegalEl Mask) T q24 :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) qi2 q24 :); have q45 := (Plot.app (Plot.app (Plot.app
                                                              (Plot.app q40 q41) q42) q43) q44 :); (Plot.app q38 (Plot.app q45 q26) :)
                                                            have q47 := @legal_fun (NSA.Obj.El Flip) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Flip) (fun x =>
                                                              Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg (toll Y qi1 S T qi2 i)) q46
                                                            have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Flip) ravg (instSummatorRElReval q18) (fun i => ravg (toll Y qi1 S T qi2 i)) q47
                                                            have q49 := Sums.mul_left _ (Scale.res G (hnatCast (hcard Pair))) q48
                                                            have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                                            have q51 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q21) (6 * (r / Scale.res G (hnatCast cols))) rfl
                                                            have q52 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q21 q22 _ (@instSupportSupp Flip q18)
                                                            have q53 := @Scale.instIsStrictOrderedRingR G
                                                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q23 (Sums.add _ q49 q51) True.intro q0)); intro; exact h.collect e ..
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left k (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Hy ℝ) := hnatCast (hcard Pair)
                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                             let q6 := Tropic.Step.one q5
                                                             let q8 := Slack 700000000
                                                             have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _
                                                               (@Slack_growth _)) (Tropic.Step.of_zero q5 q8 true q7)
                                                             have q11 := Tropic.Step.cmp_link q5 (Scale.v root) q8 q6 (@And.right _ _ (@SlackS_cmp _)) q10
                                                             let q12 := Scale.R.val (Scale.res G q2)
                                                             let q13 := q2 - q12
                                                             let q14 : (Hy ℝ) := hnatCast Current.base
                                                             let q15 := Tropic.Step.cost q5 q14
                                                             let q16 : (Hy ℝ) := hnatCast short
                                                             let q17 := q16 + 1
                                                             let q18 := q17 ^ 2
                                                             let q19 := q14 ^ 3
                                                             let q20 := Tropic.Step.cost q5 (Scale.v root)
                                                             have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q22 : (Tropic.Basis q5) := { base := 41, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                                                q15) fun h => q14)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q17) fun h => q18) (Tropic.fork q5 6 (fun h => q19) (Tropic.fork q5 7
                                                                                                (fun h => q2) fun h => Tropic.Op.sub q5 q16 q19)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q16) fun h =>
                                                               Tropic.Op.sub q5 q14 q8) (Tropic.fork q5 11 (fun h => q8) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 q2 q18) fun h => q20))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h =>
                                                               Scale.v root) fun h => 2) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 2 (Scale.v root)) (Tropic.fork q5 17 (fun h => Tropic.Step.cost q5 q8) fun h => q12)))) }
                                                             have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl)
                                                             have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
                                                             let q26 := Tropic.Step.two q5
                                                             have q27 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 10 _ 41 rfl rfl) q8 _
                                                               (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) (@Tropic.Op.subRow q5 q14 q8)))
                                                             have q29 := Tropic.spot_intro q5 q22 10 (Tropic.Op.sub q5 q14 q8) 41 rfl rfl
                                                             have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q8) base_cast)
                                                             have q33 := fun (q25 : ¬Tropic.Cmp q5 q26 q8 q14) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) q25 :);
                                                               have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) q28 (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q29 q30) :);
                                                               (Tropic.Lin.finish q5 q22 true q8 true (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q22 _ 41 rfl rfl)
                                                                  (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _))) :)
                                                             have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10
                                                             have q35 := Tropic.spot_intro q5 q22 14 (Scale.v root) 41 rfl rfl
                                                             have q37 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rscale q5 q22 _ _ (@Tropic.spot_intro q5 q22 15 _ 41 rfl rfl) q6 _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 16 _ 41 rfl rfl) _ _ q35 _ _
                                                               (@Tropic.spot_intro q5 q22 15 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                             have q38 := Tropic.spot_intro q5 q22 16 (Tropic.Op.sub q5 2 (Scale.v root)) 41 rfl rfl
                                                             have q39 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.Op.leSub q5 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                             have q42 := fun (q36 : ¬Tropic.Promo q5 true q6 (Scale.v root)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q38 q39) :);
                                                               (Tropic.Lin.finish q5 q22 true q6 true (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 1 (@Tropic.checked q5 q22 _ 41 rfl rfl)
                                                                  (Tropic.Step.pos_one q5) :)
                                                             have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                             have q44 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (root_le h) (Tropic.Step.cmp_link _ q26 _ _ q43 q11) (Tropic.Mag.rootMark q5
                                                               (Scale.v G))
                                                             let q47 := Q 509999999
                                                             have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q47 q8 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                             have q49 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                             have q54 := Tropic.Mag.ofUnit _ _ q47 _ q23
                                                             have q56 := fun (q46 : Tropic.Cmp q5 q26 (Tropic.Step.cost q5 q8) q6) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q5 q22 q47 q26 _ _
                                                               (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q46 (@Tropic.Step.cmp_link q5 q26 q8 _ (@Tropic.Step.cost_lb q5 q8) q10)
                                                               (@Tropic.Mag.twoMark q5 q47)) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) _ q50 (@Tropic.checked q5 q22 _ 41 rfl rfl) :);
                                                               have q52 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q51 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q5 q22 q47 q26 q8 _
                                                               (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) (@Tropic.Step.cost_lb q5 q8) q10 (@Tropic.Mag.twoMark q5 q47)) :);
                                                               have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) q48 q11 _
                                                               (Tropic.Mag.plus _ _ _ _ q54 _ q53) (@Tropic.checked q5 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
                                                             have q57 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                             have q60 := fun (q58 : Tropic.Good q5 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
                                                             have q69 := fun (q45 : Tropic.Cmp q5 q26 q20 q6) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q45 q60 (Tropic.Mag.rootMark q5 q26) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _
                                                               (Tropic.Mag.plus _ _ _ _ q57 _ q61) (@Tropic.checked q5 q22 _ 41 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q10 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 q26 q26 _ _
                                                               (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) (@Tropic.Step.cost_ub q5 q8 q56) (@Tropic.Step.cmp_link q5 q26 q8 _
                                                               (@Tropic.Step.cost_lb q5 q8) q10) (@Tropic.Mag.rootMark q5 q26)) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) _
                                                               (Tropic.Mag.plus _ _ _ _ q57 _ q64) (@Tropic.checked q5 q22 _ 41 rfl rfl) :); have q66 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q65 :);
                                                               have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q23) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q56 q11 _ q67 (@Tropic.checked q5 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                                                             have q70 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _ _ q35 (Tropic.Step.cost_ub _ _ q69) q60 (Tropic.Mag.twoMark q5 (Scale.v G))
                                                             have q71 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q44 _ q70)
                                                             have q72 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _ q71 (@Tropic.checked q5 q22 _ 41 rfl rfl)
                                                             have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (@And.right _ _ root_cmp) q34 q72
                                                             have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q16 _ (@Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) q6 _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _
                                                               (@Tropic.spot_intro q5 q22 8 _ 41 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q16 _ (@Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) (@Tropic.Op.subRow q5 q16 q19)))
                                                             have q78 := fun (q76 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q76)
                                                             have q79 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (Classical.byContradiction q78)
                                                             have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q75) (Tropic.Pack.spot (Nat.pow 41 1)) q79
                                                             have q82 := Tropic.spot_intro q5 q22 8 (Tropic.Op.sub q5 q16 q19) 41 rfl rfl
                                                             have q83 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 q19) short_cast)
                                                             have q86 := Iff.mpr (Tropic.Step.pow_odd q5 q14 q19 1 rfl false) (trop_hnatCast (SlackN 700000000))
                                                             have q89 := fun (q85 : Tropic.Good q5 true true q19) => have q87 := (@Iff.mp (Tropic.Good q5 false false q19) (Tropic.Good q5 false false q14)
                                                               (Tropic.Step.pow_zero_link q5 q14 q19 2 rfl) (Tropic.Step.sign_zero _ _ q86 q85) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10 q87 :)
                                                             have q91 := fun (q74 : ¬Tropic.Promo q5 true q19 q17) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) q74 :);
                                                               have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q81 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q82 q83) :);
                                                               (Tropic.Lin.finish q5 q22 true q19 true (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 41 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 41 9)))))) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.spot
                                                                  (Nat.pow 41 8)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q84) 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q89 :)
                                                             have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
                                                             have q95 := fun (q93 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q10 (@Iff.mp _ _
                                                               (Tropic.Step.pow_zero_link q5 q14 q19 2 rfl) q93)
                                                             have q96 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q26 _ _ q92 q95)
                                                             have q97 := Tropic.Mag.times _ _ _ _ q73 6
                                                             have q98 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q96
                                                             have q99 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q24 5) _ (Tropic.Mag.plus _ _ _ _ q97 _ q98)
                                                             have q102 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _ _ q35 (Tropic.Step.cost_ub _ _ q69) q60 (Tropic.Mag.twoMark q5 q47)
                                                             have q103 := Tropic.Mag.scaleLB _ _ q47 _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl)
                                                             have q107 := fun (q105 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q105)
                                                             have q117 := fun (q104 : Tropic.Cmp q5 q26 q15 q6) => have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q104 q107 (Tropic.Mag.rootMark q5 q26) :); have q109 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) _
                                                               (Tropic.Mag.plus _ _ _ _ q57 _ q108) (@Tropic.checked q5 q22 _ 41 rfl rfl) :); have q110 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) q109 :);
                                                               have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 q26 q26 _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl)
                                                               (@Tropic.Step.cost_ub q5 q8 q56) (@Tropic.Step.cmp_link q5 q26 q8 _ (@Tropic.Step.cost_lb q5 q8) q10) (Tropic.Mag.rootMark q5 q26)) _ q110 :);
                                                               have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q5 q22 q26 _ (@Tropic.Mag.weak q5 q22 q26 q26 q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) q15 _
                                                               (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) (@Tropic.Step.cost_lb q5 q14) q34 (Tropic.Mag.rootMark q5 q26)) _ (@Tropic.Mag.weak q5 q22 q26 q26 q8 _
                                                               (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) (Classical.byContradiction q33) q10 (Tropic.Mag.rootMark q5 q26))) :);
                                                               have q113 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) _ q112 (@Tropic.checked q5 q22 _ 41 rfl rfl) :);
                                                               have q114 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q23) _ q114 :);
                                                               have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 41 rfl rfl) q56 q11 _ q115
                                                               (@Tropic.checked q5 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
                                                             have q118 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) (Tropic.Step.cost_ub _ _ q117) q107
                                                               (Tropic.Mag.twoMark q5 q47)
                                                             have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q103 2) _ (Tropic.Mag.times _ _ _ _ q118 3)
                                                             have q128 := fun (q101 : Tropic.Cmp q5 q26 q17 q6) => have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 q47 _ (@Tropic.Mag.negUnit q5 q22 _
                                                               (@Tropic.Mag.ofPow q5 q22 q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) 3 rfl q34))) _ (@Tropic.Mag.plus q5 q22 q47 _
                                                               (@Tropic.Mag.weak q5 q22 q47 q26 q19 _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) q92 q95 (Tropic.Mag.twoMark q5 q47)) _
                                                               (@Tropic.Mag.weak q5 q22 q47 q26 q17 _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q101 (Tropic.Step.cmp_link _ q26 _ _ q92 q95)
                                                               (Tropic.Mag.twoMark q5 q47))) :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q119) _ q120 :); have q122 := (Tropic.Mag.forceMark _ _ _ _ _
                                                               (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) _ q121 (@Tropic.checked q5 q22 _ 41 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) (@And.left _ _ root_cmp) (Tropic.Step.cmp_link _ q26 _ _ q43 q11) q122 :); have q124 := (Tropic.Mag.plus _ _ _ _ q49 _
                                                               (Tropic.Mag.plus _ _ _ _ q102 _ q123) :); have q125 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q20 41 rfl rfl) _ q124
                                                               (@Tropic.checked q5 q22 _ 41 rfl rfl) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl)
                                                               (@And.right _ _ (@SlackS_cmp _)) q10 q125 :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q22 11 q8 41 rfl rfl) q48 q11 _ q126 (@Tropic.checked q5 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :)
                                                             have q129 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q128
                                                             have q133 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q91)
                                                             have q135 := fun (q100 : ¬Tropic.Cmp q5 q26 q17 q16) => have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) q100 :);
                                                               have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) q130 :);
                                                               have q132 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q17 _ (@Tropic.Lin.radd q5 q22 q16 _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) q6 _
                                                               (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) rfl)) _ q131 :);
                                                               (Tropic.Lin.finish q5 q22 true q17 true (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) q132 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q133 :)
                                                             have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) (Classical.byContradiction q135)
                                                               (Tropic.Step.cmp_link _ q26 _ _ q92 q95) (Tropic.Mag.twoMark q5 (Scale.v G))
                                                             have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofPow q5 q22 q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) q19 _
                                                               (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) 3 rfl q34)) 2) _ (Tropic.Mag.times _ _ _ _ q136 2)
                                                             have q140 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 q19) short_cast)
                                                             have q145 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q82 q19 _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q16 _
                                                               (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) (@Tropic.Op.subRow q5 q16 q19)))
                                                             have q149 := fun (q144 : ¬Tropic.Cmp q5 q26 q19 q16) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) q144 :);
                                                               have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) q146 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q82 q83) :);
                                                               (Tropic.Lin.finish q5 q22 true q19 true (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) 0
                                                                  (@Tropic.checked q5 q22 _ 41 rfl rfl) q89 :)
                                                             have q152 := fun (q143 : Tropic.Good q5 true true q16) => have q150 := (Tropic.Step.sign_zero q5 q16 (trop_hnatCast short) q143 :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q95 q150 :)
                                                             have q154 := fun (q138 : ¬Tropic.Cmp q5 q26 q16 q19) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q138 :);
                                                               have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))
                                                               (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q82 q140) :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q16 _ (@Tropic.Lin.radd q5 q22 _ _ q82 q19 _
                                                               (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) (@Tropic.Op.subRow q5 q16 q19))) _ q141 :);
                                                               (Tropic.Lin.finish q5 q22 true q16 true (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) q142 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q152 :)
                                                             have q155 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q95
                                                             have q156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 9 q16 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) (Classical.byContradiction q154) q155
                                                               (Tropic.Mag.twoMark q5 (Scale.v G))
                                                             have q159 := Tropic.spot_intro q5 q22 12 (Tropic.Op.sub q5 q2 q18) 41 rfl rfl
                                                             have q160 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q18) pair_card)
                                                             have q165 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q159 q18 _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) q2 _
                                                               (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) (@Tropic.Op.subRow q5 q2 q18)))
                                                             have q167 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q18) pair_card)
                                                             have q171 := fun (q169 : Tropic.Good q5 true true q18) => Tropic.Step.cmp_link _ q26 _ _ q92 q95 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q17 q18 1 rfl)
                                                               (@Tropic.Step.sign_zero q5 q18 (@Tropic.Step.pow_even q5 q17 q18 1 rfl) q169))
                                                             have q173 := fun (q164 : ¬Tropic.Cmp q5 q26 q18 q2) => have q166 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) q164 :);
                                                               have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) q166 (Tropic.Pack.spot (Nat.pow 41 12))
                                                               (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q159 q167) :); (Tropic.Lin.finish q5 q22 true q18 true (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot
                                                                                                                    (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.spot (Nat.pow 41 12)))) (Tropic.Lin.plus _ _ _ _ _ q165 _ q168) 0
                                                                                                                    (@Tropic.checked q5 q22 _ 41 rfl rfl) q171 :)
                                                             have q176 := fun (q174 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ q26 _ _ q92 q95 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q17 q18 1 rfl) q174)
                                                             have q179 := fun (q163 : Tropic.Good q5 true true q2) => have q177 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard Pair)) q163 :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q176 q177 :)
                                                             have q181 := fun (q157 : ¬Tropic.Cmp q5 q26 q2 q18) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) q157 :);
                                                               have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))
                                                               (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q159 q160) :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q2 _ (@Tropic.Lin.radd q5 q22 _ _
                                                               (@Tropic.spot_intro q5 q22 12 _ 41 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl)
                                                               (@Tropic.Op.subRow q5 q2 q18))) _ q161 :); (Tropic.Lin.finish q5 q22 true q2 true (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 41 12))))) q162 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q179 :)
                                                             have q182 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q176
                                                             have q183 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) (Classical.byContradiction q181) q182
                                                               (Tropic.Mag.twoMark q5 (Scale.v G))
                                                             have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q156 2) _ q183
                                                             have q185 := Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q137 _ q184)
                                                             have q187 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 41 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 _ 7 q2 41 rfl rfl) q3 q11 _ q185 (@Tropic.checked q5 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :)
                                                             have q188 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q187)
                                                             have q189 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q188
                                                             have q191 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 18 q12 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl)
                                                               (Tropic.Op.subRow q5 q2 q12)
                                                             have q192 := Tropic.Lin.rzPlus _ _ _ q191 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q159 q18 _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) q2 _
                                                               (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) (@Tropic.Op.subRow q5 q2 q18)))
                                                             have q195 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) (Tropic.Step.pow_even q5 q17 q18 1 rfl)
                                                             have q196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 5)) q195 (Tropic.Pack.spot (Nat.pow 41 12)) (@Tropic.Lin.ofGood q5 q22 _ q12 _ _ _ q159 q167)
                                                             have q205 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl)
                                                             have q206 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.times _ _ _ _ q205 6)
                                                             have q207 := Tropic.Mag.plus _ _ _ _ q206 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q26 q15 _
                                                               (Tropic.spot_intro q5 q22 2 q15 41 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) (Tropic.Step.cost_ub _ _ q117) q107 (Tropic.Mag.twoMark q5 (Scale.v G))) 6) _
                                                               (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.negUnit q5 q22 _ q96)))
                                                             have q208 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q22 _ (@Tropic.Mag.ofPow q5 q22 q14 _ (Tropic.spot_intro q5 q22 3 q14 41 rfl rfl) q19 _
                                                               (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) 3 rfl q34))
                                                             have q209 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q208 2) _ (@Tropic.Mag.times q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q26 q19 _
                                                               (Tropic.spot_intro q5 q22 6 q19 41 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 4 q17 41 rfl rfl) q92 q95 (Tropic.Mag.twoMark q5 (Scale.v G))) 2)
                                                             have q210 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 5 q18 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) (Classical.byContradiction q173) q176
                                                               (Tropic.Mag.twoMark q5 (Scale.v G))
                                                             have q220 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 6)) (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) 6) (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) 2) (Tropic.Pack.times
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 41 7)))))))) 41 rfl rfl
                                                             have q222 := fun (q1 : ¬0 ≤ Scale.res G q2) => have q198 := (fun (q197 : Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q197) :); have q200 := (fun
                                                               (q190 : ¬Tropic.Promo q5 true q12 q13) => have q193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q13 41 rfl rfl) q190 :);
                                                               have q194 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q192) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q193 :);
                                                               (Tropic.Lin.finish q5 q22 true q12 false (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.spot_intro q5 q22 18 q12 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 12))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q194 _ q196) 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q198 :) :); have q201 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200) :);
                                                               have q204 := (fun (q202 : Tropic.Good q5 false false q12) => have q203 := (@Iff.mpr _ (Tropic.Good q5 true false q12) (@RTrop.le G 0 (Scale.res G q2))
                                                               (Tropic.Step.of_zero q5 q12 false q202) :); (q1 q203 :) :); have q212 := (Tropic.Lin.ofGood _ _ true q2 true _ _ (Tropic.spot_intro q5 q22 18 q12 41 rfl rfl)
                                                               (Tropic.Step.sign_cover _ _ q198) :); have q217 := (fun (q211 : ¬Tropic.Cmp q5 q26 q2 q13) => have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (Tropic.spot_intro q5 q22 0 q13 41 rfl rfl) q211 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q212 (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 41 0))) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q2 _ q191) _ q214 :); (Tropic.Lin.finish q5 q22 true q2 true
                                                               (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                                                               (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))) q215 0 (@Tropic.checked q5 q22 _ 41 rfl rfl) q179 :) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q5 q22 7 q2 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q13 41 rfl rfl) (Classical.byContradiction q217) q182 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                               have q219 := (Tropic.Mag.plus _ _ _ _ q209 _ (Tropic.Mag.plus _ _ _ _ q210 _ q218) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q5 q22 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 41 rfl rfl) q189 (Tropic.Step.cmp_link _ q26 _ _ q201 q204) _
                                                               (Tropic.Mag.plus _ _ _ _ q207 _ q219) q220 :); (Tropic.Mag.finish _ _ q221 :)
                                                             exact Classical.byContradiction q222))) _).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Hy ℝ) := hnatCast (hcard Pair)
           let q3 : (Hy ℝ) := hnatCast Current.base
           let q4 := Scale.res G q3
           let q5 := r / q4 ^ 45
           let q6 := Scale.res G q2 * q5
           have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
           let q8 : (Hy ℝ) := hnatCast cols
           let q9 := 6 * (r / Scale.res G q8)
           have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
           let q13 := Tropic.Step.one q12
           let q15 := Scale.R.val (Scale.res G q8)
           let q16 := q8 - q15
           let q18 := q3 ^ 100
           let q19 := Tropic.Step.cost q12 (Scale.v root)
           let q20 := Tropic.Step.cost q12 q3
           let q21 := Slack 700000000
           let q22 : (Hy ℝ) := hnatCast short + 1
           let q23 := q22 ^ 2
           let q24 := q3 ^ 3
           let q25 := Scale.R.val (Scale.res G q2)
           let q26 := q2 - q25
           let q27 := Scale.R.val q4
           let q28 := q27 ^ 45
           let q29 := Tropic.Op.inv q12 q28
           let q30 := Scale.R.val r / Scale.R.val (q4 ^ 45)
           let q31 := q25 * Scale.R.val q5
           let q32 := q27 ^ 38
           let q33 := Tropic.Op.inv q12 q32
           let q34 := Scale.R.val r / Scale.R.val (q4 ^ 38)
           let q35 := Scale.R.val r / q15
           let q36 := q3 - q27
           let q37 := @Tropic.Basis.mk q12 (nat_lit 22217) (@Tropic.fork q12 (nat_lit 17) (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q19) fun h => q13) (Tropic.fork q12 2 (fun h => Scale.v root)
             fun h => q20)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q3) fun h => q8) (Tropic.fork q12 6 (fun h => q18) (Tropic.fork q12 7 (fun h => q21) fun h => Tropic.Step.cost q12 q21)))) (Tropic.fork q12 12 (Tropic.fork q12 10
             (Tropic.fork q12 9 (fun h => Tropic.Op.sub q12 q3 q21) fun h => q16) (Tropic.fork q12 11 (fun h => q15) fun h => Tropic.Op.sub q12 q8 q18)) (Tropic.fork q12 14 (Tropic.fork q12 13 (fun h => Tropic.Op.sub q12 q2 q23) fun h =>
             q23) (Tropic.fork q12 15 (fun h => q2) (Tropic.fork q12 16 (fun h => hnatCast short) fun h => q22))))) (@Tropic.fork q12 (nat_lit 26) (Tropic.fork q12 21 (Tropic.fork q12 19 (Tropic.fork q12 18 (fun h => Tropic.Op.sub q12
             (hnatCast short) q24) fun h => q24) (Tropic.fork q12 20 (fun h => q25) fun h => q26)) (Tropic.fork q12 23 (Tropic.fork q12 22 (fun h => q27) fun h => q28) (Tropic.fork q12 24 (fun h => q29) (Tropic.fork q12 25 (fun h =>
             Scale.R.val r) fun h => q30)))) (@Tropic.fork q12 (nat_lit 31) (@Tropic.fork q12 (nat_lit 28) (Tropic.fork q12 27 (fun h => q31) fun h => q32) (@Tropic.fork q12 (nat_lit 29) (fun h => q33) (@Tropic.fork q12 (nat_lit 30)
             (fun h => q34) (fun (x49 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 6) (Scale.R.val (r / Scale.res G q8)))))) (Tropic.fork q12 33 (Tropic.fork q12 32 (fun h => q35)
             fun h => Scale.R.val q6 + Scale.R.val q9) (Tropic.fork q12 34 (fun h => Tropic.Op.sub q12 (Scale.R.val q6 + Scale.R.val q9) q34) (Tropic.fork q12 35 (fun h => q36) fun h => Tropic.Op.inv q12 q15))))))
           have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q37 10 q16 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl) (Tropic.Op.subRow q12 q8 q15)
           have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 12 _ 22217 rfl rfl) q18 _ (@Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q8 _ (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl)
             (@Tropic.Op.subRow q12 q8 q18))
           have q40 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
           have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Op.subRow q12 q3 q27)
           have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 9 _ 22217 rfl rfl) q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _
             (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (@Tropic.Op.subRow q12 q3 q21)))
           let q52 := Tropic.Step.two q12
           let q53 := Q 509999999
           have q54 := @Iff.mp _ (¬Tropic.Cmp q12 q53 q21 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
           let q56 := Tropic.Step.zero q12
           have q58 := fun (q55 : Tropic.Good q12 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q12 true true q21) (Tropic.Op.ltNot q12 q56 q21) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q12 q21 true q55)
           have q59 := Tropic.Step.cmp_link q12 (Scale.v root) q21 q13 (@And.right _ _ (@SlackS_cmp _)) q58
           have q60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl)
           have q61 := Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q60)
           have q62 := Tropic.spot_intro q12 q37 2 (Scale.v root) 22217 rfl rfl
           have q66 := fun (q64 : Tropic.Good q12 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q64)
           have q71 := fun (q63 : Tropic.Cmp q12 q52 q19 q13) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q63 q66
             (Tropic.Mag.twoMark q12 q53) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q67) (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q58 q68 :);
             have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q69 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             (Tropic.Mag.finish _ _ q70 :)
           have q72 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ _ q62 (Tropic.Step.cost_ub _ _ q71) q66 (Tropic.Mag.twoMark q12 q53)
           have q73 := Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.cost_ub _ _ q71) q66
           have q76 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 9 _ 22217 rfl rfl) q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _
             (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (@Tropic.Op.subRow q12 q3 q21)))
           have q78 := Tropic.spot_intro q12 q37 9 (Tropic.Op.sub q12 q3 q21) 22217 rfl rfl
           have q79 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q3 q21) base_cast)
           have q82 := fun (q75 : ¬Tropic.Cmp q12 q52 q21 q3) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q75 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 4))) q77 (Tropic.Pack.spot (Nat.pow 22217 9)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q78 q79) :);
             (Tropic.Lin.finish q12 q37 true q21 true (Tropic.Pack.spot (Nat.pow 22217 7)) (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 22217 9)) (Tropic.Pack.spot (Nat.pow 22217 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))) (Tropic.Pack.spot
                (Nat.pow 22217 9)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q80) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q56 q21) (@And.left _ _ (@Slack_growth _))) :)
           have q84 := fun (q74 : Tropic.Good q12 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q3 q18 99 rfl) q74)
           have q88 := Tropic.spot_intro q12 q37 25 (Scale.R.val r) 22217 rfl rfl
           have q91 := fun (q89 : Tropic.Good q12 false false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q12 true true (Scale.R.val r)) (Tropic.Op.ltNot q12 q56
             (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.of_zero q12 (Scale.R.val r) true q89)
           have q114 := Tropic.Mag.scaleLB _ _ q53 _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl)
           have q117 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q60)
           have q121 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ _ q62 (Tropic.Step.cost_ub _ _ q71) q66 (Tropic.Mag.rootMark q12 q52)
           have q127 := fun (q116 : Tropic.Cmp q12 q52 (Tropic.Step.cost q12 q21) q13) => have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.weak q12 q37 q52 q52 _ _ (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) q13 _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q116 (@Tropic.Step.cmp_link q12 q52 q21 _ (@Tropic.Step.cost_lb q12 q21) q58) (@Tropic.Mag.rootMark q12 q52)) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _
             (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) _ q118 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.left _ _
             (@SlackS_cmp _)) q73 q119 :); have q122 := (Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ q122
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q124 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) q123 :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q60) _ q124 :);
             have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) q71 q59 _ q125 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             (Tropic.Mag.finish _ _ q126 :)
           have q130 := fun (q128 : Tropic.Good q12 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q128)
           have q140 := fun (q115 : Tropic.Cmp q12 q52 q20 q13) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q115 q130
             (Tropic.Mag.rootMark q12 q52) :); have q132 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q117 _ q131) (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             have q133 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) q132 :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q37 q52 q52 _ _ (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) q21 _
             (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (@Tropic.Step.cost_ub q12 q21 q127) (@Tropic.Step.cmp_link q12 q52 q21 _ (@Tropic.Step.cost_lb q12 q21) q58) (Tropic.Mag.rootMark q12 q52)) _ q133 :);
             have q135 := (Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.plus q12 q37 q52 _ (@Tropic.Mag.weak q12 q37 q52 q52 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q20 _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl)
             (@Tropic.Step.cost_lb q12 q3) (@Tropic.Step.cmp_link q12 q52 q21 q3 (Classical.byContradiction q82) q58) (Tropic.Mag.rootMark q12 q52)) _ (@Tropic.Mag.weak q12 q37 q52 q52 q21 _
             (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Classical.byContradiction q82) q58 (Tropic.Mag.rootMark q12 q52))) :); have q136 := (Tropic.Mag.forceMark _ _ _ _ _
             (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) _ q135 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q137 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) q136 :);
             have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q60) _ q137 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _
             (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) q127 q59 _ q138 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :)
           have q141 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.twoMark q12 q53)
           have q142 := Tropic.Mag.ofUnit _ _ q53 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q18 _ (@Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) 100 rfl
             (@Tropic.Step.cmp_link q12 q52 q21 q3 (Classical.byContradiction q82) q58)))
           have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q141 62) _ q142
           have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q114 61) _ q143
           have q147 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q37 _ _ (@Tropic.spot_intro q12 q37 31 _ 22217 rfl rfl) q35 _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) 1 6 (@Tropic.Op.scaleMul q12 _ q35 _ 1 6 rfl
             (@Tropic.Op.castRow q12 6)))
           have q148 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q37 q31 _ (@Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) _ _ (@Tropic.spot_intro q12 q37 31 _ 22217 rfl rfl) _ _ (@Tropic.spot_intro q12 q37 33 _ 22217 rfl rfl) rfl) _
             (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 34 _ 22217 rfl rfl) q34 _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) _ _ (@Tropic.spot_intro q12 q37 33 _ 22217 rfl rfl)
             (@Tropic.Op.subRow q12 _ q34)))
           have q149 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q147 _ q148)
           have q152 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 q26 _ (@Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q2 _
             (@Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (@Tropic.Op.subRow q12 q2 q25)))
           have q155 := Tropic.Mag.ofUnit _ _ q53 _ q60
           have q181 := fun (q179 : ¬Tropic.Good q12 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q12 true true (Scale.R.val r)) (Tropic.Op.ltNot q12 q56
             (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q179)
           have q182 := Tropic.Step.prod_sign q12 (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12 (Scale.R.val r) q32) false false (Classical.byContradiction q181) (@Iff.mpr _ _ (@Tropic.Step.inv_good q12 q32 q33 rfl _ _)
             (@Tropic.Step.pow_even q12 q27 q32 19 rfl))
           have q194 := Tropic.spot_intro q12 q37 13 (Tropic.Op.sub q12 q2 q23) 22217 rfl rfl
           have q195 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q2 q23) pair_card)
           have q200 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ q194 q23 _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl)
             (@Tropic.Op.subRow q12 q2 q23)))
           have q202 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q2 q23) pair_card)
           have q206 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 16 _ 22217 rfl rfl) q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q22 _
             (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q37 _ (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 18 _ 22217 rfl rfl) q24 _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) _ _
             (@Tropic.spot_intro q12 q37 16 _ 22217 rfl rfl) (@Tropic.Op.subRow q12 _ q24)))
           have q209 := fun (q207 : ¬Tropic.Good q12 true false q13) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q207)
           have q210 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (Classical.byContradiction q209)
           have q211 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q206) (Tropic.Pack.spot (Nat.pow 22217 1)) q210
           have q213 := Tropic.spot_intro q12 q37 18 (Tropic.Op.sub q12 (hnatCast short) q24) 22217 rfl rfl
           have q214 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ q24) short_cast)
           have q217 := Iff.mpr (Tropic.Step.pow_odd q12 q3 q24 1 rfl false) (trop_hnatCast (SlackN 700000000))
           have q220 := fun (q216 : Tropic.Good q12 true true q24) => have q218 := (@Iff.mp (Tropic.Good q12 false false q24) (Tropic.Good q12 false false q3) (Tropic.Step.pow_zero_link q12 q3 q24 2 rfl)
             (Tropic.Step.sign_zero _ _ q217 q216) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58 q218 :)
           have q222 := fun (q205 : ¬Tropic.Promo q12 true q24 q22) => have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q205 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 17))) q212 (Tropic.Pack.spot (Nat.pow 22217 18)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q213 q214) :);
             (Tropic.Lin.finish q12 q37 true q24 true (Tropic.Pack.spot (Nat.pow 22217 19)) (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 16)) (Tropic.Pack.spot (Nat.pow 22217 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 22217 18)) (Tropic.Pack.spot (Nat.pow 22217 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 16)))))) (Tropic.Pack.spot (Nat.pow 22217 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 22217 17))) (Tropic.Pack.spot (Nat.pow 22217 18)))) (Tropic.Lin.plus _ _ _ _ _ q211 _ q215) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q220 :)
           have q223 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q222)
           have q226 := fun (q224 : Tropic.Good q12 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q12 q3 q24 2 rfl) q224)
           have q228 := fun (q204 : Tropic.Good q12 true true q23) => Tropic.Step.cmp_link _ q52 _ _ q223 q226 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q22 q23 1 rfl) (@Tropic.Step.sign_zero q12 q23
             (@Tropic.Step.pow_even q12 q22 q23 1 rfl) q204))
           have q230 := fun (q199 : ¬Tropic.Cmp q12 q52 q23 q2) => have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q199 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 15))) q201 (Tropic.Pack.spot (Nat.pow 22217 13)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q194 q202) :);
             (Tropic.Lin.finish q12 q37 true q23 true (Tropic.Pack.spot (Nat.pow 22217 14)) (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 22217 13)) (Tropic.Pack.spot (Nat.pow 22217 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))) (Tropic.Pack.spot
                (Nat.pow 22217 13)))) (Tropic.Lin.plus _ _ _ _ _ q200 _ q203) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q228 :)
           have q233 := fun (q231 : Tropic.Good q12 false false q23) => Tropic.Step.cmp_link _ q52 _ _ q223 q226 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q22 q23 1 rfl) q231)
           have q236 := fun (q198 : Tropic.Good q12 true true q2) => have q234 := (Tropic.Step.sign_zero q12 q2 (trop_hnatCast (hcard Pair)) q198 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q233 q234 :)
           have q238 := fun (q192 : ¬Tropic.Cmp q12 q52 q2 q23) => have q193 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) q192 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 14))) q193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q194 q195) :); have q197 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q2 _
             (@Tropic.Lin.radd q12 q37 _ _ (@Tropic.spot_intro q12 q37 13 _ 22217 rfl rfl) q23 _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl)
             (@Tropic.Op.subRow q12 q2 q23))) _ q196 :); (Tropic.Lin.finish q12 q37 true q2 true (Tropic.Pack.spot (Nat.pow 22217 15)) (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 22217 13)) (Tropic.Pack.spot (Nat.pow 22217 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 22217 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 13))))) q197 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q236 :)
           have q239 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q233
           have q241 := fun (q191 : Tropic.Good q12 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) q239 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q12 q22 q23 1 rfl) q191)
           have q242 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) _ rfl q241
           have q243 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q53 _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q24 _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) 3 rfl
             (@Tropic.Step.cmp_link q12 q52 q21 q3 (Classical.byContradiction q82) q58))) 2
           have q244 := Tropic.Mag.ofUnit _ _ q53 _ q242
           have q254 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q3 q21) base_cast)
           have q261 := fun (q257 : Tropic.Good q12 true true q3) => have q258 := (Iff.mpr (Tropic.Step.pow_odd q12 q3 q24 1 rfl true) q257 :); have q259 := (@Iff.mp (Tropic.Good q12 false false q24) (Tropic.Good q12 false false q3)
             (Tropic.Step.pow_zero_link q12 q3 q24 2 rfl) (Tropic.Step.sign_zero _ _ q217 q258) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58 q259 :)
           have q263 := fun (q252 : ¬Tropic.Cmp q12 q52 q3 q21) => have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q252 :); have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 7))) q253 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 9))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q78 q254) :); have q256 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q3 _
             (@Tropic.Lin.radd q12 q37 _ _ q78 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (@Tropic.Op.subRow q12 q3 q21))) _ q255 :);
             (Tropic.Lin.finish q12 q37 true q3 true (Tropic.Pack.spot (Nat.pow 22217 4)) (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 9))
                (Tropic.Pack.spot (Nat.pow 22217 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 22217 9))))) q256 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q261 :)
           have q264 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58
           have q265 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (Classical.byContradiction q263) q264 (Tropic.Mag.twoMark q12 q53)
           have q267 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) (Classical.byContradiction q238) q239 (Tropic.Mag.twoMark q12 q53)
           have q278 := @Iff.mp _ (Tropic.Good q12 false false (Tropic.Op.sub q12 (hnatCast short) q24)) (Tropic.Op.eqSub q12 (hnatCast short) q24) short_cast
           have q294 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q60) 5
           have q297 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q22 _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q23 _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) 2 rfl
             (@Tropic.Step.cmp_link q12 q52 q24 q22 q223 q226)))
           have q300 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q24 _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) 3 rfl q264))
           have q301 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q300 2) _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q24 _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) q22 _
             (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q223 q226 (@Tropic.Mag.twoMark q12 _)) 2)
           have q336 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl)
           have q337 := Tropic.Mag.weak _ _ _ q52 _ _ (@Tropic.spot_intro q12 q37 8 _ 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (Tropic.Step.cost_ub _ _ q127) (@Tropic.Step.cmp_link q12 q52 q21 _
             (@Tropic.Step.cost_lb q12 q21) q58) (Tropic.Mag.twoMark q12 (Scale.v G))
           have q338 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q337 100) _ (@Tropic.Mag.ofUnit q12 q37 _ _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q18 _
             (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) 100 rfl q264)))
           have q339 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q336 100) _ q338
           have q366 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q60)
           have q367 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl)
           have q368 := Tropic.Mag.plus _ _ _ _ q366 _ (Tropic.Mag.times _ _ _ _ q367 6)
           have q369 := Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q20 _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) q3 _
             (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.twoMark q12 (Scale.v G))) 6) _ q297)
           have q497 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q60) 4462
           have q505 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) 100 rfl q264))
           have q521 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q60) 99
           have q530 := Tropic.spot_intro q12 q37 12 (Tropic.Op.sub q12 q8 q18) 22217 rfl rfl
           have q531 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q8 q18) cols_cast)
           have q535 := fun (q533 : Tropic.Good q12 true true q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q3 q18 99 rfl) (@Tropic.Step.sign_zero q12 q18
             (@Tropic.Step.pow_even q12 q3 q18 50 rfl) q533))
           have q539 := Tropic.Mag.plus _ _ _ _ q366 _ (Tropic.Mag.times _ _ _ _ q367 100)
           have q545 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.twoMark q12 (Scale.v G))
           have q546 := Tropic.Mag.plus _ _ _ _ q366 _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ _ _ _ q62 q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@root_le G κ C V f X r Y h) q73 (Tropic.Mag.rootMark q12
             (Scale.v G))) _ (@Tropic.Mag.weak q12 q37 _ q52 q19 _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ _ q62 (Tropic.Step.cost_ub _ _ q71) q66 (Tropic.Mag.twoMark q12 (Scale.v G))))
           have q547 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ q546 (@Tropic.checked q12 q37 _ 22217 rfl rfl)
           have q548 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.right _ _ root_cmp) q264 q547
           have q549 := Tropic.Mag.plus _ _ _ _ q366 _ (Tropic.Mag.plus _ _ _ _ q545 _ q548)
           have q550 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ q549 (@Tropic.checked q12 q37 _ 22217 rfl rfl)
           have q551 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) q550
           have q552 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q60
           have q553 := Tropic.Mag.times _ _ _ _ q551 100
           have q556 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q8 q18) cols_cast)
           have q564 := Tropic.checked q12 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 12)) (Tropic.Pack.spot (Nat.pow 22217 6))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5))) (Tropic.Pack.spot (Nat.pow 22217 12)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 6))) 1))) 22217 rfl rfl
           have q566 := fun (q560 : ¬Tropic.Cmp q12 q52 q18 q8) => have q561 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl) q560 :); have q562 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 5))) q561 (Tropic.Pack.spot (Nat.pow 22217 12)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q530 q531) :); have q563 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q18 _ q39) _ q562 :);
             (Tropic.Lin.finish q12 q37 true q18 true (Tropic.Pack.spot (Nat.pow 22217 6)) (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 22217 12)) (Tropic.Pack.spot (Nat.pow 22217 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5))) (Tropic.Pack.spot
                (Nat.pow 22217 12)))) q563 0 q564 q535 :)
           have q569 := fun (q559 : Tropic.Good q12 true true q8) => have q567 := (Tropic.Step.sign_zero q12 q8 (trop_hnatCast cols) q559 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q566) q84 q567 :)
           have q571 := fun (q554 : ¬Tropic.Cmp q12 q52 q8 q18) => have q555 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q554 :); have q557 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 6))) q555 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 12))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q530 q556) :); have q558 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q8 _
             (@Tropic.Lin.radd q12 q37 _ _ q530 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q8 _ (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl) (@Tropic.Op.subRow q12 q8 q18))) _ q557 :);
             (Tropic.Lin.finish q12 q37 true q8 true (Tropic.Pack.spot (Nat.pow 22217 5)) (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 12))
                (Tropic.Pack.spot (Nat.pow 22217 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 22217 12))))) q558 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q569 :)
           have q572 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q566) q84
           have q573 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 5 q8 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) (Classical.byContradiction q571) q572 (Tropic.Mag.twoMark q12 (Scale.v G))
           have q574 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 _ _ (@Tropic.Mag.ofPow q12 q37 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) 100 rfl q264)) _ q573
           have q575 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q20 _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl)
             (@Tropic.Step.cost_lb q12 q3) q264 (Tropic.Mag.twoMark q12 (Scale.v G))) 100) _ q574
           have q576 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q552 _ q553) _ q575
           have q578 := fun (q1 : (¬q6 + q9 ≤ r / q4 ^ 38 :)) => have q173 := (fun (q171 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 (Scale.R.val q6 + Scale.R.val q9) q34)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
             (@Tropic.Op.leSub q12 _ q34) (@Tropic.Step.sign_cover q12 _ q171))) :); have q174 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (@Tropic.spot_intro q12 q37 34 _ 22217 rfl rfl) (Classical.byContradiction q173) :); have q526 := (fun
             (q41 : Tropic.Promo q12 true q18 q15) => have q85 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q84 :); have q86 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) _ _
             (@Tropic.spot_intro q12 q37 36 _ 22217 rfl rfl) rfl q85 :); have q87 := (Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q86) :); have q94 := (fun (q92 : Tropic.Good q12 false false (Tropic.Op.inv q12 q15)) =>
             Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q15 _ rfl _ _) q92) :); have q95 := (Tropic.Step.prod_nz q12 (Scale.R.val r) (Tropic.Op.inv q12 q15) q35
             (Tropic.Op.divRow q12 (Scale.R.val r) q15) q91 q94 :); have q96 := (Tropic.Mag.ofMul _ _ _ _ q88 _ _ (@Tropic.spot_intro q12 q37 36 _ 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Tropic.Op.divRow q12
             (Scale.R.val r) q15) q95 :); have q97 := (Tropic.Mag.ofUnit _ _ q53 _ q96 :); have q145 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (Tropic.Mag.twoMark q12 q53) :); have q442 := (fun (q292 : Tropic.Promo q12 true q2 q25) => have q295 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q292) q239 :);
             have q296 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) q295 (Tropic.Mag.rootMark q12 (Scale.v G)) :);
             have q302 := (Tropic.Mag.plus _ _ _ _ q301 _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q23 _ (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl)
             (Classical.byContradiction q230) q233 (@Tropic.Mag.twoMark q12 _)) _ (@Tropic.Mag.weak q12 q37 _ q52 q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q292) q239 (@Tropic.Mag.twoMark q12 _))) :); have q304 := (fun (q293 : ¬Tropic.Cmp q12 (Scale.v G) q3 q13) => have q298 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 _ _
             (@Tropic.Mag.strong q12 q37 _ _ q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q293 q59) 5) _ q297 :); have q299 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q294 _ q296) _ q298 :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q293 q59 _
             (Tropic.Mag.plus _ _ _ _ q299 _ q302) (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q303 :) :); have q305 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q304) :);
             have q306 := (@Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q36) (@Iff.refl _) q305 :); have q362 := (fun (q360 : ¬Tropic.Cmp q12 (Scale.v G) q2 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q12 q37 _ _ q13 _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q360 q59 _ (@Tropic.Mag.plus q12 q37 _ _ q296 _ (@Tropic.Mag.weak q12 q37 _ q52 q2 _
             (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q239 (Tropic.Mag.twoMark q12 (Scale.v G))))
             (@Tropic.checked q12 q37 _ 22217 rfl rfl)) :); have q363 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q362) :); have q364 := (@Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q26)
             (@Iff.refl _) q363 :); have q372 := (fun (q359 : Tropic.Promo q12 false q25 q26) => have q365 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q359) q295 :); have q370 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.plus q12 q37 _ _ (Tropic.Mag.times _ _ _ _ q300 2) _ (@Tropic.Mag.weak q12 q37 _ q52 q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q26 _ (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q359) q295 (Tropic.Mag.twoMark q12 (Scale.v G)))) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q24 _
             (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) q22 _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q223 q226 (Tropic.Mag.twoMark q12 (Scale.v G))) 2) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q23 _
             (Tropic.spot_intro q12 q37 14 q23 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (Classical.byContradiction q230) q233 (Tropic.Mag.twoMark q12 (Scale.v G))) _ (@Tropic.Mag.weak q12 q37 _ q52 q2 _
             (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q239 (Tropic.Mag.twoMark q12 (Scale.v G))))) :);
             have q371 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q364 q365 _ (Tropic.Mag.plus _ _ _ _ q369 _ q370)
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q371 :) :); have q373 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) q372 :); have q376 := (fun
             (q357 : ¬Tropic.Cmp q12 q52 q25 q2) => have q358 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q357 :); have q374 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 15))) q358 (Tropic.Pack.spot (Nat.pow 22217 21)) q373 :); (Tropic.Lin.finish q12 q37 true q25 true (Tropic.Pack.spot (Nat.pow 22217 20)) (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 21)) (Tropic.Pack.spot (Nat.pow 22217 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))))) (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 15))) (Tropic.Pack.spot (Nat.pow 22217 21)))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q374) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q292) :) :);
             have q377 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (Classical.byContradiction q376) q295 (Tropic.Mag.twoMark q12 q53) :);
             have q433 := (fun (q308 : Tropic.Promo q12 true q21 q27) => have q309 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q308) q58 :); have q310 := (Tropic.Mag.ofPow _ _ _ _
             (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 28 q32 22217 rfl rfl) _ rfl q309 :); have q313 := (fun (q311 : Tropic.Good q12 false false q32) => Tropic.Step.cmp_link _ q52 _ _
             (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q32 37 rfl) q311) :); have q314 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q37 28 q32 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 29 q33 22217 rfl rfl) rfl q313 :); have q317 := (fun (q315 : Tropic.Good q12 false false q33) => Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (@Iff.mp _ _
             (@Tropic.Step.pow_zero_link q12 q27 q32 37 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q32 q33 rfl _ _) q315)) :); have q318 := (Tropic.Step.prod_nz q12 (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12
             (Scale.R.val r) q32) q91 q317 :); have q319 := (Tropic.Mag.ofMul _ _ _ _ q88 _ _ (Tropic.spot_intro q12 q37 29 q33 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) (Tropic.Op.divRow q12
             (Scale.R.val r) q32) q318 :); have q320 := (Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q319) :); have q321 := (Tropic.Mag.ofUnit _ _ q53 _ q314 :); have q322 := (Tropic.Mag.ofUnit _ _ q53 _ q310 :);
             have q323 := (Tropic.Mag.plus _ _ _ _ q321 _ q320 :); have q324 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q97) _ (Tropic.Mag.plus _ _ _ _ q322 _ q323) :); have q329 := (Tropic.Mag.ofUnit _ _
             (Scale.v G) _ q310 :); have q330 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q314 :); have q331 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q319) :); have q342 := (Tropic.Mag.plus _ _ _ _ q155 _
             (@Tropic.Mag.ofUnit q12 q37 q53 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q28 _ (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) 45 rfl q309))) :);
             have q345 := (fun (q343 : Tropic.Good q12 false false q28) => Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q28 44 rfl) q343) :);
             have q346 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 24 q29 22217 rfl rfl) rfl q345 :); have q347 := (Tropic.Mag.ofUnit _ _ q53 _
             (Tropic.Mag.negUnit _ _ _ q346) :); have q350 := (fun (q348 : Tropic.Good q12 false false q29) => Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (@Iff.mp _ _
             (@Tropic.Step.pow_zero_link q12 q27 q28 44 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q28 q29 rfl _ _) q348)) :); have q351 := (Tropic.Step.prod_nz q12 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q12
             (Scale.R.val r) q28) q91 q350 :); have q352 := (Tropic.Mag.ofMul _ _ _ _ q88 _ _ (Tropic.spot_intro q12 q37 24 q29 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 26 q30 22217 rfl rfl) (Tropic.Op.divRow q12
             (Scale.R.val r) q28) q351 :); have q353 := (Tropic.Mag.ofUnit _ _ q53 _ q352 :); have q354 := (Tropic.Mag.plus _ _ _ _ q342 _ (Tropic.Mag.plus _ _ _ _ q347 _ q353) :); have q355 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.ofUnit q12 q37 q53 _ (@Tropic.Mag.ofMul q12 q37 q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q30 _ (Tropic.spot_intro q12 q37 26 q30 22217 rfl rfl) q31 _
             (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) rfl (@Tropic.Step.prod_nz q12 q25 q30 q31 rfl q295 q351))) _ q322 :); have q356 := (Tropic.Mag.plus _ _ _ _ q354 _ (Tropic.Mag.plus _ _ _ _ q355 _ q323) :);
             have q378 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.weak q12 q37 q53 q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (Tropic.Mag.twoMark q12 q53)) 7) _ q377 :); have q379 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q244 _ q243) _ q378 :); have q382 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.ofUnit q12 q37 q53 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q28 _ (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) 45 rfl q309))) _ q347 :);
             have q383 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q155 5) _ q382 :); have q384 := (Tropic.Mag.plus _ _ _ _ q353 _ (@Tropic.Mag.ofUnit q12 q37 q53 _ (@Tropic.Mag.ofMul q12 q37 q25 _
             (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q30 _ (Tropic.spot_intro q12 q37 26 q30 22217 rfl rfl) q31 _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) rfl (@Tropic.Step.prod_nz q12 q25 q30 q31 rfl q295 q351))) :);
             have q385 := (Tropic.Mag.plus _ _ _ _ q384 _ (@Tropic.Mag.plus q12 q37 q53 _ q322 _ q321) :); have q386 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q53 _ q320 _ q244) _ (@Tropic.Mag.plus q12 q37 q53 _
             (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.strong q12 q37 q53 q53 q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59) 6) _ (@Tropic.Mag.times q12 q37 q53 _
             (@Tropic.Mag.weak q12 q37 q53 q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q308) q58 (Tropic.Mag.twoMark q12 q53)) 7)) :);
             have q402 := (fun (q341 : Tropic.Cmp q12 q52 q34 q31) => have q390 := (fun (q381 : Tropic.Cmp q12 q52 q22 q13) => have q387 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q53 _ q377 _
             (@Tropic.Mag.weak q12 q37 q53 q52 q34 _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) q31 _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) q341 q318 (Tropic.Mag.twoMark q12 q53))) _ (@Tropic.Mag.plus q12 q37 q53 _ q267 _
             (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.weak q12 q37 q53 q52 q22 _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q381 q241 (Tropic.Mag.twoMark q12 q53)) 2)) :);
             have q388 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q383 _ q385) _ (Tropic.Mag.plus _ _ _ _ q386 _ q387) :); have q389 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q388 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q389 :) :); have q391 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q390 :); have q392 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q22 _ q206) (Tropic.Pack.spot (Nat.pow 22217 1)) q391 :); have q396 := (fun
             (q380 : ¬Tropic.Cmp q12 q52 q22 q24) => have q393 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) q380 :); have q394 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
             (Nat.pow 22217 19)) q393 (Tropic.Pack.spot (Nat.pow 22217 18)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q213 q278) :); (Tropic.Lin.finish q12 q37 false q22 false (Tropic.Pack.spot (Nat.pow 22217 17))
             (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 16)) (Tropic.Pack.spot
             (Nat.pow 22217 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 18)) (Tropic.Pack.spot (Nat.pow 22217 19))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 16)))))) (Tropic.Pack.spot (Nat.pow 22217 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 19)) (Tropic.Pack.spot (Nat.pow 22217 18)))) (Tropic.Lin.plus _ _ _ _ _ q392 _ q394) 0
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) q241 :) :); have q397 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl)
             (Classical.byContradiction q396) q241 (Tropic.Mag.twoMark q12 q53) :); have q398 := (Tropic.Mag.plus _ _ _ _ q267 _ (Tropic.Mag.times _ _ _ _ q397 2) :); have q399 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q53 _
             (@Tropic.Mag.weak q12 q37 q53 q52 q34 _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) q31 _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) q341 q318 (Tropic.Mag.twoMark q12 q53)) _
             (Tropic.Mag.times _ _ _ _ q265 6)) _ q398 :); have q400 := (Tropic.Mag.plus _ _ _ _ q356 _ (Tropic.Mag.plus _ _ _ _ q379 _ q399) :); have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q400 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q401 :) :);
             have q403 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) q402 :); have q404 := (Tropic.Lin.plus _ _ _ _ _ q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 27))) q403 :);
             have q410 := (fun (q408 : Tropic.Good q12 true true q34) => Tropic.Step.prod_nz q12 (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12 (Scale.R.val r) q32) q91 q317 (Tropic.Step.sign_zero _ _ q182 q408) :); have q412 := (fun
             (q340 : ¬Tropic.Cmp q12 q52 q34 q35) => have q405 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) q340 :); have q406 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 32))) q405 6 :); have q407 := (Tropic.Lin.plus _ _ _ _ _ q406 (Tropic.Pack.spot (Nat.pow 22217 34)) q174 :); (Tropic.Lin.finish q12 q37 true q34 true (Tropic.Pack.spot (Nat.pow 22217 30))
             (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 31)) 1) (Tropic.Pack.swap
             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 32)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 27)) (Tropic.Pack.spot (Nat.pow 22217 31))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 34)) (Tropic.Pack.spot (Nat.pow 22217 30))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 33))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 27)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 32))) 6) (Tropic.Pack.spot (Nat.pow 22217 34))))
             (Tropic.Lin.plus _ _ _ _ _ q404 _ q407) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q410 :) :); have q413 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Classical.byContradiction q412) q318 (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q414 := (Tropic.Mag.plus _ _ _ _ q413 _ (@Tropic.Mag.times q12 q37 _ _
             (@Tropic.Mag.weak q12 q37 _ q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Classical.byContradiction q82) q58 (Tropic.Mag.twoMark q12 (Scale.v G))) 100) :);
             have q418 := (fun (q327 : Tropic.Promo q12 false q27 q36) => have q328 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q327) q309 :); have q332 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
             (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q306 q328 :); have q333 := (Tropic.Mag.plus _ _ _ _ q331 _ (Tropic.Mag.times _ _ _ _ q332 37) :);
             have q334 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q329 _ q330) _ q333 :); have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.ofUnit q12 q37 _ _
             (Tropic.Mag.negUnit _ _ _ q60)) 38) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.ofUnit q12 q37 _ _ (Tropic.Mag.negUnit _ _ _ q86)) _ (@Tropic.Mag.ofUnit q12 q37 _ _ q96))) _ q334 :); have q415 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q36 _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q327) q309 (Tropic.Mag.twoMark q12 (Scale.v G))) 38) _ (@Tropic.Mag.weak q12 q37 _ q52 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q15 _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (Tropic.Mag.twoMark q12 (Scale.v G)))) _ q414 :); have q416 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q339 _ q415) :); have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q306 q328 _ q416 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q417 :) :);
             have q419 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q418 :); have q423 := (fun (q325 : ¬Tropic.Cmp q12 q52 q27 q3) => have q326 := (Tropic.Lin.ofSmall _ _ true _ true _ _
             (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q325 :); have q420 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))) q326 (Tropic.Pack.spot (Nat.pow 22217 35)) q419 :);
             have q421 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q27 _ (@Tropic.Lin.rzNeg q12 q37 _ q45)) _ q420 :); (Tropic.Lin.finish q12 q37 true q27 true (Tropic.Pack.spot (Nat.pow 22217 22))
             (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 35)) (Tropic.Pack.spot (Nat.pow 22217 22))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))) (Tropic.Pack.spot (Nat.pow 22217 35)))) q421 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl)
             (Tropic.Step.promo_sign _ _ _ _ q308) :) :); have q424 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Classical.byContradiction q423) q309
             (Tropic.Mag.twoMark q12 q53) :); have q425 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q424 38) _ (@Tropic.Mag.plus q12 q37 q53 _ q145 _ (@Tropic.Mag.weak q12 q37 q53 q52 q34 _
             (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) q35 _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Classical.byContradiction q412) q318 (Tropic.Mag.twoMark q12 q53))) :); have q426 := (Tropic.Mag.plus _ _ _ _ q324 _
             (Tropic.Mag.plus _ _ _ _ q144 _ q425) :); have q427 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ q426 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             have q428 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.left _ _ root_cmp) q73 q427 :); have q429 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q72 _ q428) :);
             have q430 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ q429 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q431 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q58 q430 :); have q432 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q431 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q432 :) :);
             have q434 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q433 :); have q435 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 22))) q434 :); have q439 := (fun (q307 : ¬Tropic.Promo q12 true q21 q36) => have q436 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q307 :);
             have q437 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 35))) q436 (Tropic.Pack.spot (Nat.pow 22217 9)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q78 q79) :); (Tropic.Lin.finish q12 q37 true q21 true
             (Tropic.Pack.spot (Nat.pow 22217 7)) (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 35))
             (Tropic.Pack.spot (Nat.pow 22217 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 9)) (Tropic.Pack.spot (Nat.pow 22217 7)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 35))) (Tropic.Pack.spot
             (Nat.pow 22217 9)))) (Tropic.Lin.plus _ _ _ _ _ q435 _ q437) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q56 q21) (@And.left _ _ (@Slack_growth _))) :) :);
             have q440 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q439) :); have q441 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q306 (Tropic.Step.cmp_link _ q52 _ _ q440 q58) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.plus q12 q37 _ _ q366 _ q336) _ (@Tropic.Mag.plus q12 q37 _ _ q337 _
             (@Tropic.Mag.weak q12 q37 _ q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q36 _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q440 q58 (Tropic.Mag.twoMark q12 (Scale.v G)))))
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q441 :) :); have q443 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q442 :); have q448 := (fun
             (q291 : ¬Tropic.Promo q12 true q2 q26) => have q444 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) q291 :); have q445 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 20))) q443 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 21))) q444 :); have q446 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q2 _ (@Tropic.Lin.radd q12 q37 q26 _
             (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) q2 _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (@Tropic.Op.subRow q12 q2 q25))) _ q445 :);
             (Tropic.Lin.finish q12 q37 true q2 true (Tropic.Pack.spot (Nat.pow 22217 15)) (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 21))
             (Tropic.Pack.spot (Nat.pow 22217 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 20))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 21))))) q446 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q236 :) :); have q450 := (fun (q290 : ¬Tropic.Good q12 true false q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q448)
             (Tropic.Step.sign_cover _ _ q290) :); have q452 := (fun (q289 : Tropic.Promo q12 false q25 q26) => Tropic.Step.promo_sign _ _ _ _ q289 (Classical.byContradiction q450) :); have q453 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 21 q26 22217 rfl rfl) q452 :); have q509 := (fun (q47 : Tropic.Promo q12 true q21 q27) => have q98 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q58 :);
             have q99 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 28 q32 22217 rfl rfl) _ rfl q98 :); have q102 := (fun (q100 : Tropic.Good q12 false false q32) =>
             Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q32 37 rfl) q100) :); have q103 := (Tropic.Mag.ofInv _ _ _ _
             (Tropic.spot_intro q12 q37 28 q32 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 29 q33 22217 rfl rfl) rfl q102 :); have q106 := (fun (q104 : Tropic.Good q12 false false q33) => Tropic.Step.cmp_link _ q52 _ _
             (Tropic.Step.promo_cmp _ _ _ _ q47) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q32 37 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q32 q33 rfl _ _) q104)) :); have q107 := (Tropic.Step.prod_nz q12
             (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12 (Scale.R.val r) q32) q91 q106 :); have q108 := (Tropic.Mag.ofMul _ _ _ _ q88 _ _ (Tropic.spot_intro q12 q37 29 q33 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) (Tropic.Op.divRow q12 (Scale.R.val r) q32) q107 :); have q109 := (Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q108) :);
             have q110 := (Tropic.Mag.ofUnit _ _ q53 _ q103 :); have q111 := (Tropic.Mag.ofUnit _ _ q53 _ q99 :); have q112 := (Tropic.Mag.plus _ _ _ _ q110 _ q109 :); have q113 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q87 _ q97) _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) :); have q154 := (Tropic.Mag.ofUnit _ _ q53 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q27 _
             (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q28 _ (@Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) 45 rfl q98)) :); have q158 := (fun (q156 : Tropic.Good q12 false false q28) => Tropic.Step.cmp_link _ q52 _ _
             (Tropic.Step.promo_cmp _ _ _ _ q47) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q28 44 rfl) q156) :); have q159 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 24 q29 22217 rfl rfl) rfl q158 :); have q160 := (Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q159) :); have q163 := (fun (q161 : Tropic.Good q12 false false q29) =>
             Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q58 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q27 q28 44 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q28 q29 rfl _ _) q161)) :);
             have q164 := (Tropic.Step.prod_nz q12 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q12 (Scale.R.val r) q28) q91 q163 :); have q165 := (Tropic.Mag.ofMul _ _ _ _ q88 _ _ (Tropic.spot_intro q12 q37 24 q29 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 26 q30 22217 rfl rfl) (Tropic.Op.divRow q12 (Scale.R.val r) q28) q164 :); have q166 := (Tropic.Mag.ofUnit _ _ q53 _ q165 :); have q167 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q155 _ q154) _ (Tropic.Mag.plus _ _ _ _ q160 _ q166) :); have q184 := (fun (q178 : Tropic.Good q12 true true q34) => Tropic.Step.prod_nz q12 (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12
             (Scale.R.val r) q32) q91 q106 (Tropic.Step.sign_zero _ _ q182 q178) :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q53 _ q109 _ q244) _ (@Tropic.Mag.plus q12 q37 q53 _ (@Tropic.Mag.times q12 q37 q53 _
             (@Tropic.Mag.strong q12 q37 q53 q53 q13 _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59) 6) _ (@Tropic.Mag.times q12 q37 q53 _
             (@Tropic.Mag.weak q12 q37 q53 q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q58 (Tropic.Mag.twoMark q12 q53)) 7)) :);
             have q459 := (fun (q457 : ¬Tropic.Good q12 true false q29) => Tropic.Step.promo_sign _ _ _ _ q47 (@Iff.mp _ _ (@Tropic.Step.pow_odd q12 q27 q28 22 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q28 q29 rfl _ _)
             (@Tropic.Step.sign_cover q12 q29 q457))) :); have q460 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q12 (Scale.R.val r) q28) false false (Classical.byContradiction q181)
             (Classical.byContradiction q459) :); have q466 := (fun (q146 : ¬Tropic.Cmp q12 q52 q34 q35) => have q169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) q146 :);
             have q170 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 32))) q169 6 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ q170 (Tropic.Pack.spot (Nat.pow 22217 34)) q174 :); have q186 := (fun
             (q168 : ¬Tropic.Cmp q12 q52 q34 q31) => have q176 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) q168 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q149 (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 27))) q176 :); (Tropic.Lin.finish q12 q37 true q34 true (Tropic.Pack.spot (Nat.pow 22217 30)) (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 32)) 6)))) (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 27)) (Tropic.Pack.spot (Nat.pow 22217 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 22217 34)) (Tropic.Pack.spot (Nat.pow 22217 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 33))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 27)))) (Tropic.Pack.plus
             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 32))) 6) (Tropic.Pack.spot (Nat.pow 22217 34)))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q175) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q184 :) :);
             have q187 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) q107 :); have q188 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 26 q30 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) rfl q187 :); have q189 := (Tropic.Mag.ofUnit _ _ q53 _ q188 :); have q190 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q189 _ q111) _ q112 :); have q247 := (fun (q245 : Tropic.Good q12 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) q107
             (Tropic.Step.prod_left q12 q25 q30 q31 rfl q245) :); have q251 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl)
             (Classical.byContradiction q186) q107 (Tropic.Mag.twoMark q12 q53) :); have q266 := (Tropic.Mag.plus _ _ _ _ q251 _ (Tropic.Mag.times _ _ _ _ q265 6) :); have q287 := (fun (q153 : Tropic.Cmp q12 q52 q25 q2) =>
             have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q153 q247 (Tropic.Mag.twoMark q12 q53) :); have q249 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.weak q12 q37 q53 q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q58
             (Tropic.Mag.twoMark q12 q53)) 7) _ q248 :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q244 _ q243) _ q249 :); have q274 := (fun (q269 : Tropic.Cmp q12 q52 q22 q13) => have q271 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.plus q12 q37 q53 _ q248 _ q251) _ (@Tropic.Mag.plus q12 q37 q53 _ q267 _ (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.weak q12 q37 q53 q52 q22 _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) q13 _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q269 q241 (Tropic.Mag.twoMark q12 q53)) 2)) :); have q272 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q53 _ (@Tropic.Mag.plus q12 q37 q53 _
             (@Tropic.Mag.times q12 q37 q53 _ q155 5) _ (@Tropic.Mag.plus q12 q37 q53 _ q154 _ q160)) _ (@Tropic.Mag.plus q12 q37 q53 _ (@Tropic.Mag.plus q12 q37 q53 _ q166 _ q189) _ (@Tropic.Mag.plus q12 q37 q53 _ q111 _ q110))) _
             (Tropic.Mag.plus _ _ _ _ q270 _ q271) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q272
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :); have q275 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q274 :);
             have q276 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q22 _ q206) (Tropic.Pack.spot (Nat.pow 22217 1)) q275 :); have q281 := (fun (q268 : ¬Tropic.Cmp q12 q52 q22 q24) =>
             have q277 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) q268 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 22217 19)) q277 (Tropic.Pack.spot
             (Nat.pow 22217 18)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q213 q278) :); (Tropic.Lin.finish q12 q37 false q22 false (Tropic.Pack.spot (Nat.pow 22217 17)) (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 16)) (Tropic.Pack.spot (Nat.pow 22217 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 17)))))
             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 18)) (Tropic.Pack.spot (Nat.pow 22217 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 16)))))) (Tropic.Pack.spot
             (Nat.pow 22217 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 19)) (Tropic.Pack.spot (Nat.pow 22217 18)))) (Tropic.Lin.plus _ _ _ _ _ q276 _ q279) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q241 :) :);
             have q282 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 17 q22 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 19 q24 22217 rfl rfl) (Classical.byContradiction q281) q241 (Tropic.Mag.twoMark q12 q53) :);
             have q283 := (Tropic.Mag.plus _ _ _ _ q267 _ (Tropic.Mag.times _ _ _ _ q282 2) :); have q284 := (Tropic.Mag.plus _ _ _ _ q250 _ (Tropic.Mag.plus _ _ _ _ q266 _ q283) :); have q285 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.plus _ _ _ _ q167 _ q190) _ q284 :); have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q285
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q286 :) :); have q288 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 15 q2 22217 rfl rfl) q287 :);
             have q454 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))) q288 (Tropic.Pack.spot (Nat.pow 22217 21)) q453 :); have q456 := (fun (q151 : ¬Tropic.Good q12 true true q25) =>
             Tropic.Lin.finish q12 q37 true q25 true (Tropic.Pack.spot (Nat.pow 22217 20)) (Tropic.spot_intro q12 q37 20 q25 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 22217 21)) (Tropic.Pack.spot (Nat.pow 22217 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 15))) (Tropic.Pack.spot
             (Nat.pow 22217 21)))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q454) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q151 :); have q461 := (Tropic.Step.prod_sign q12 q25 q30 q31 rfl true false (Classical.byContradiction q456) q460 :);
             have q462 := (fun (q150 : Tropic.Promo q12 true q34 q31) => Tropic.Step.promo_sign _ _ _ _ q150 q461 :); have q463 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 27 q31 22217 rfl rfl) q462 :);
             have q464 := (Tropic.Lin.plus _ _ _ _ _ q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 27))) q463 :); (Tropic.Lin.finish q12 q37 true q34 true (Tropic.Pack.spot (Nat.pow 22217 30))
             (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 31)) 1) (Tropic.Pack.swap
             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 22217 32)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 27)) (Tropic.Pack.spot (Nat.pow 22217 31))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 22217 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 34)) (Tropic.Pack.spot (Nat.pow 22217 30))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 33))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 27)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 32))) 6) (Tropic.Pack.spot (Nat.pow 22217 34))))
             (Tropic.Lin.plus _ _ _ _ _ q464 _ q175) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q184 :) :); have q467 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Classical.byContradiction q466) q107 (Tropic.Mag.twoMark q12 q53) :); have q476 := (fun (q51 : Tropic.Cmp q12 q52 q27 q3) => have q468 := (Tropic.Mag.plus _ _ _ _
             (@Tropic.Mag.times q12 q37 q53 _ (@Tropic.Mag.weak q12 q37 q53 q52 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q51 q98 (Tropic.Mag.twoMark q12 q53)) 38) _
             (Tropic.Mag.plus _ _ _ _ q145 _ q467) :); have q469 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q144 _ q468) :); have q470 := (Tropic.Mag.forceMark _ _ _ _ _
             (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) _ q469 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q471 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl)
             (@And.left _ _ root_cmp) q73 q470 :); have q472 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q72 _ q471) :); have q473 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 22217 rfl rfl) _ q472
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); have q474 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@And.right _ _
             (@SlackS_cmp _)) q58 q473 :); have q475 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q54 q59 _ q474
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q475 :) :); have q477 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q476 :); have q482 := (fun
             (q50 : ¬Tropic.Promo q12 false q27 q36) => have q478 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q50 :); have q479 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 4))) q477 (Tropic.Pack.spot (Nat.pow 22217 35)) q478 :); have q480 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q37 _ q27 _ (@Tropic.Lin.rzNeg q12 q37 _ q45)) _ q479 :);
             (Tropic.Lin.finish q12 q37 true q27 true (Tropic.Pack.spot (Nat.pow 22217 22)) (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 22217 35)) (Tropic.Pack.spot (Nat.pow 22217 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4))) (Tropic.Pack.spot
             (Nat.pow 22217 35)))) q480 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q47) :) :); have q483 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q482) :);
             have q484 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q99 :); have q485 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q103 :); have q486 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q108) :);
             have q491 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q36 _
             (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q483 q98 (Tropic.Mag.twoMark q12 (Scale.v G))) 38) _ (@Tropic.Mag.weak q12 q37 _ q52 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q15 _
             (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (Tropic.Mag.twoMark q12 (Scale.v G)))) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q34 _
             (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) q35 _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Classical.byContradiction q466) q107 (Tropic.Mag.twoMark q12 (Scale.v G))) _ (@Tropic.Mag.times q12 q37 _ _
             (@Tropic.Mag.weak q12 q37 _ q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Classical.byContradiction q82) q58 (Tropic.Mag.twoMark q12 (Scale.v G))) 100)) :);
             have q494 := (fun (q49 : ¬Tropic.Cmp q12 (Scale.v G) q13 q36) => have q487 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q49
             (Tropic.Step.cmp_link _ q52 _ _ q483 q98) :); have q488 := (Tropic.Mag.plus _ _ _ _ q486 _ (Tropic.Mag.times _ _ _ _ q487 37) :); have q489 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q484 _ q485) _ q488 :);
             have q490 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ q366 38) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.ofUnit q12 q37 _ _ (Tropic.Mag.negUnit _ _ _ q86)) _
             (@Tropic.Mag.ofUnit q12 q37 _ _ q96))) _ q489 :); have q492 := (Tropic.Mag.plus _ _ _ _ q490 _ (Tropic.Mag.plus _ _ _ _ q339 _ q491) :); have q493 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q49 (Tropic.Step.cmp_link _ q52 _ _ q483 q98) _ q492 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :);
             (Tropic.Mag.finish _ _ q493 :) :); have q496 := (fun (q48 : Tropic.Cmp q12 (Scale.v G) q3 q13) => @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q36) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q48)
             (Classical.byContradiction q494) :); have q498 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q27 _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q28 _
             (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) 45 rfl q98)) :); have q499 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q498 38) _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.ofUnit q12 q37 _ _
             (Tropic.Mag.negUnit _ _ _ q86)) 45) :); have q500 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q497 _ q499) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.ofUnit q12 q37 _ _ q96) 45) _
             (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ q484 45) _ (@Tropic.Mag.times q12 q37 _ _ q485 45))) :); have q501 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 23 q28 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@Scale.R.mod G (q4 ^ 45 :)) q158 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q502 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q496 q59 :); have q503 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q501 38) _ (Tropic.Mag.times _ _ _ _ q502 4499) :);
             have q504 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 _ _ q486 45) _ q503 :); have q506 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q505 45) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _
             (@Tropic.Mag.weak q12 q37 _ q52 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q15 _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (Tropic.Mag.twoMark q12 (Scale.v G))) 45) _
             (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q34 _ (Tropic.spot_intro q12 q37 30 q34 22217 rfl rfl) q35 _ (Tropic.spot_intro q12 q37 32 q35 22217 rfl rfl) (Classical.byContradiction q466) q107
             (Tropic.Mag.twoMark q12 (Scale.v G))) 45)) :); have q507 := (Tropic.Mag.plus _ _ _ _ q500 _ (Tropic.Mag.plus _ _ _ _ q504 _ q506) :); have q508 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q496 q59 _ q507 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q508 :) :);
             have q510 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 22 q27 22217 rfl rfl) q509 :); have q511 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 22217 22))) q510 :); have q515 := (fun (q44 : ¬Tropic.Promo q12 true q21 q36) => have q512 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q44 :);
             have q513 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 35))) q512 (Tropic.Pack.spot (Nat.pow 22217 9)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q78 q79) :); (Tropic.Lin.finish q12 q37 true q21 true
             (Tropic.Pack.spot (Nat.pow 22217 7)) (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 35))
             (Tropic.Pack.spot (Nat.pow 22217 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 9)) (Tropic.Pack.spot (Nat.pow 22217 7)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 35))) (Tropic.Pack.spot
             (Nat.pow 22217 9)))) (Tropic.Lin.plus _ _ _ _ _ q511 _ q513) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q56 q21) (@And.left _ _ (@Slack_growth _))) :) :);
             have q516 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q515) :); have q518 := (fun (q43 : ¬Tropic.Cmp q12 (Scale.v G) q13 q36) => have q517 := (Tropic.Mag.forceOut _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q43 (Tropic.Step.cmp_link _ q52 _ _ q516 q58) _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.plus q12 q37 _ _ q366 _ q336) _
             (@Tropic.Mag.plus q12 q37 _ _ q337 _ (@Tropic.Mag.weak q12 q37 _ q52 q21 _ (Tropic.spot_intro q12 q37 7 q21 22217 rfl rfl) q36 _ (Tropic.spot_intro q12 q37 35 q36 22217 rfl rfl) q516 q58 (Tropic.Mag.twoMark q12 (Scale.v G)))))
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q517 :) :); have q520 := (fun (q42 : Tropic.Cmp q12 (Scale.v G) q3 q13) => @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q36) (@Iff.refl _)
             (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q42) (Classical.byContradiction q518) :); have q522 := (Tropic.Mag.plus _ _ _ _ q521 _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.strong q12 q37 _ _ q13 _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q520 q59) 99) :); have q523 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) _ _
             (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) (@Scale.R.mod G (Scale.res G q8)) q85 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q524 := (Tropic.Mag.plus _ _ _ _ q523 _ (@Tropic.Mag.plus q12 q37 _ _ q505 _
             (@Tropic.Mag.weak q12 q37 _ q52 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q15 _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q84 (Tropic.Mag.twoMark q12 (Scale.v G)))) :);
             have q525 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q13 22217 rfl rfl) _ _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) q520 q59 _ (Tropic.Mag.plus _ _ _ _ q522 _ q524)
             (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q525 :) :); have q527 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q37 11 q15 22217 rfl rfl) q526 :);
             have q528 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 11))) q527 :); have q537 := (fun (q17 : ¬Tropic.Promo q12 true q18 q16) => have q529 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
             (Tropic.spot_intro q12 q37 10 q16 22217 rfl rfl) q17 :); have q532 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 10))) q529 (Tropic.Pack.spot (Nat.pow 22217 12))
             (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q530 q531) :); (Tropic.Lin.finish q12 q37 true q18 true (Tropic.Pack.spot (Nat.pow 22217 6)) (@Tropic.spot_intro q12 _ 6 q18 22217 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 10)) (Tropic.Pack.spot (Nat.pow 22217 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 22217 12)) (Tropic.Pack.spot (Nat.pow 22217 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 11))))
             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 22217 10))) (Tropic.Pack.spot (Nat.pow 22217 12)))) (Tropic.Lin.plus _ _ _ _ _ q528 _ q532) 0 (@Tropic.checked q12 q37 _ 22217 rfl rfl) q535 :) :);
             have q538 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q537) :); have q540 := (Tropic.Mag.plus _ _ _ _ q539 _ (@Tropic.Mag.plus q12 q37 _ _ (@Tropic.Mag.times q12 q37 _ _ (@Tropic.Mag.weak q12 q37 _ q52 q20 _
             (Tropic.spot_intro q12 q37 3 q20 22217 rfl rfl) q3 _ (Tropic.spot_intro q12 q37 4 q3 22217 rfl rfl) (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.twoMark q12 (Scale.v G))) 100) _ (@Tropic.Mag.plus q12 q37 _ _ q505 _
             (@Tropic.Mag.weak q12 q37 _ q52 q18 _ (Tropic.spot_intro q12 q37 6 q18 22217 rfl rfl) q16 _ (Tropic.spot_intro q12 q37 10 q16 22217 rfl rfl) q538 q84 (Tropic.Mag.twoMark q12 (Scale.v G))))) :); have q542 := (fun
             (q14 : ¬Tropic.Cmp q12 (Scale.v G) q13 q16) => have q541 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 10 q16 22217 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 1 q13 22217 rfl rfl) q14
             (Tropic.Step.cmp_link _ q52 _ _ q538 q84) _ q540 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q541 :) :); have q544 := (fun (q10 : Tropic.Cmp q12 (Scale.v G) q8 q13) => @Iff.mp _ (¬Tropic.Cmp q12
             (Scale.v G) q13 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q8) q10) (Classical.byContradiction q542) :); have q577 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 22217 rfl rfl) _ _
             (@Tropic.spot_intro _ _ 5 q8 22217 rfl rfl) q544 q59 _ q576 (@Tropic.checked q12 q37 _ 22217 rfl rfl) :); (Tropic.Mag.finish _ _ q577 :)
           exact Classical.byContradiction q578))
